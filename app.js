(() => {
  const { createChart, createModelGraph, createDetailedNodePlugin, sexScheme, expanderKey } = topola;
  const $ = id => document.getElementById(id);
  const svg = $('tree'), viewport = $('viewport'), chartG = $('chart'), details = $('details');

  // ---------- state ----------
  let people = new Map();       // id -> person (our JSON, with derived .unions / .spouses)
  let unions = [];              // marriages + implicit partnerships
  let childrenOf = new Map();
  let adoptedChildrenOf = new Map();   // adoptive parent id -> child ids
  let marriagesList = [];             // unions derived from events: {id, partners, type, date, place, endDate}
  let graph = null, chart = null;
  let firstId = null, startId = null, baseGen = 0;
  let collapsed = new Set();
  let selectedId = null;
  let layoutMode = 'fit';       // how the next layout positions the view: fit | center | keep
  let lastOrigin = null;
  let tf = { x: 0, y: 0, k: 1 };
  let view = ['start'];         // what the details panel shows: start | hint | person id | family id (re-rendered on language change)
  let currentData = null;       // last successfully loaded JSON (what "Download JSON" saves)

  const pairKey = (a, b) => [a, b].sort().join('|');
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  // Google Maps search link for a place, searched exactly as written.
  const placeLink = place => {
    if (!place) return '';
    const url = 'https://www.google.com/maps/search/?api=1&query=' + encodeURIComponent(place);
    return `<a href="${url}" target="_blank" rel="noopener noreferrer" title="${esc(t('maps.open'))}">${esc(place)}</a>`;
  };
  // Label of a stored type / subtype (marriage, divorce, ...): translated when known, else the key made readable.
  const typeLabel = k => {
    const key = 'type.' + String(k).replace(/[-_ ]/g, '');
    const s = t(key);
    if (s !== key) return s;
    const w = String(k).replace(/_/g, ' ');
    return w.charAt(0).toUpperCase() + w.slice(1);
  };

  // ---------- JSON -> Topola model ----------
  // Dates are shown exactly as stored (YYYY, YYYY-MM or YYYY-MM-DD), not reformatted for a locale.
  function parseDate(s) {
    return s ? { text: String(s) } : undefined;
  }
  function eventOf(date, place) {
    const e = {};
    const d = parseDate(date);
    if (d) e.date = d;
    if (place) e.place = place;
    return e.date || e.place ? e : undefined;
  }

  // ---------- event format (version 2) ----------
  // The file holds `people` (identity: surname, given, gender, notes) and `events` (birth, death, union, ...).
  // flatten() derives the per-person fields the rest of the app reads (name, birthday, parents, ...).
  // Derived fields are never written back to the file.
  const personName = p => p.display || [p.surname, p.given].filter(Boolean).join(' ') || p.id;
  const NON_PARENT_SUBTYPES = new Set(['surrogate', 'donor']);   // recorded on a birth, but not part of the tree
  const roleIds = (e, role, ids) => (e.participants || []).filter(x => x.role === role && ids.has(x.person)).map(x => x.person);

  function flatten(data) {
    const list = data && data.people;
    if (!Array.isArray(list) || !list.length) throw new Error('JSON needs a non-empty "people" array');
    const ids = new Set(list.map(p => p.id));
    const flat = new Map(list.map(p => [p.id, { ...p, name: personName(p), parents: [], adoptiveParents: [], adoptions: [] }]));
    const seen = new Set();                       // for single-valued facts the first event in array order wins
    const unionList = [], seps = [];
    for (const e of data.events || []) {
      if (e.type === 'birth') {
        const [c] = roleIds(e, 'child', ids);
        if (!c || seen.has('birth|' + c)) continue;
        seen.add('birth|' + c);
        const p = flat.get(c);
        if (e.date) p.birthday = e.date;
        if (e.place) p.birthplace = e.place;
        p.parents = [...new Set((e.participants || []).filter(x => x.role === 'parent' && ids.has(x.person) && x.person !== c
          && !NON_PARENT_SUBTYPES.has(x.subtype)).map(x => x.person))].slice(0, 2);
      } else if (e.type === 'death') {
        const [c] = roleIds(e, 'deceased', ids);
        if (!c || seen.has('death|' + c)) continue;
        seen.add('death|' + c);
        const p = flat.get(c);
        if (e.date) p.deathday = e.date;
        if (e.place) p.deathplace = e.place;
      } else if (e.type === 'adoption') {
        const [c] = roleIds(e, 'child', ids);
        if (!c) continue;
        const parents = [...new Set(roleIds(e, 'parent', ids))].filter(x => x !== c);
        if (!parents.length) continue;
        const p = flat.get(c);
        p.adoptions.push({ id: e.id, date: e.date || '', parents });
        for (const x of parents) if (!p.adoptiveParents.includes(x)) p.adoptiveParents.push(x);
      } else if (e.type === 'union') {
        const ps = roleIds(e, 'partner', ids);
        if (ps.length !== 2 || ps[0] === ps[1]) { console.warn('Skipping invalid union', e); continue; }
        unionList.push({ id: e.id, partners: ps, type: e.subtype || 'partnership', date: e.date || '', place: e.place || '', endDate: '' });
      } else if (e.type === 'separation') seps.push(e);
    }
    for (const e of seps) {
      const ps = roleIds(e, 'partner', ids);
      const u = unionList.find(x => x.id === e.union) || (ps.length === 2 && !e.union && unionList.find(x => pairKey(x.partners[0], x.partners[1]) === pairKey(ps[0], ps[1])));
      if (u && !u.endDate) u.endDate = e.date || '';
    }
    for (const p of flat.values()) {
      for (const k of ['surname', 'given', 'display']) if (p[k] === undefined) delete p[k];
    }
    return { flat, marriages: unionList };
  }

  // Migration 1 -> 2: converts the flat format (name, birthday, father, mother, marriages[]) to events, in place.
  function migrateV1ToV2(data) {
    const events = [];
    const ev = (type, participants, fields) => {
      const e = { id: 'e' + (events.length + 1), type };
      for (const [k, v] of Object.entries(fields || {})) if (v) e[k] = v;
      e.participants = participants;
      events.push(e);
      return e;
    };
    for (const p of data.people) {
      const q = { id: p.id };
      const parts = String(p.name || '').split(/\s+/).filter(Boolean);
      if (parts.length === 1) q[/sson$|son$/.test(parts[0]) ? 'surname' : 'given'] = parts[0];
      else if (parts.length > 1) { q.surname = parts[0]; q.given = parts.slice(1).join(' '); }
      if (p.gender) q.gender = p.gender;
      if (p.notes) q.notes = p.notes;
      for (const k of Object.keys(p)) if (!['id', 'name', 'gender', 'notes', 'birthday', 'birthplace', 'deathday', 'deathplace', 'occupation', 'father', 'mother'].includes(k)) q[k] = p[k];
      const parents = [p.father, p.mother].filter(Boolean);
      if (p.birthday || p.birthplace || parents.length) {
        ev('birth', [{ person: p.id, role: 'child' }, ...parents.map(x => ({ person: x, role: 'parent' }))], { date: p.birthday, place: p.birthplace });
      }
      if (p.deathday || p.deathplace) ev('death', [{ person: p.id, role: 'deceased' }], { date: p.deathday, place: p.deathplace });
      if (p.occupation) ev('career', [{ person: p.id, role: 'person' }], { subtype: 'occupation', value: p.occupation });
      Object.keys(p).forEach(k => delete p[k]);
      Object.assign(p, q);
    }
    for (const m of data.marriages || []) {
      const parts = (m.partners || []).map(x => ({ person: x, role: 'partner' }));
      const u = ev('union', parts, { subtype: m.type || 'partnership', date: m.date, place: m.place });
      if (m.endDate) ev('separation', parts, { subtype: 'divorce', date: m.endDate, union: u.id });
    }
    delete data.marriages;
    data.events = events;
  }

  function buildModel(data) {
    const { flat, marriages } = flatten(data);
    people = flat;
    marriagesList = marriages;
    for (const p of people.values()) {
      p.parents = p.parents.filter(id => people.has(id) && id !== p.id);
      p.unions = []; p.spouses = [];
    }
    adoptedChildrenOf = new Map();
    for (const p of people.values()) for (const a of p.adoptiveParents) {
      if (!adoptedChildrenOf.has(a)) adoptedChildrenOf.set(a, []);
      adoptedChildrenOf.get(a).push(p.id);
    }
    // marriages / partnerships
    unions = [];
    const known = new Set();
    marriages.forEach(m => {
      unions.push({ ...m, implicit: false });
      known.add(pairKey(m.partners[0], m.partners[1]));
    });
    for (const p of people.values()) {          // two parents without a marriage => implicit partnership
      if (p.parents.length < 2) continue;
      const k = pairKey(p.parents[0], p.parents[1]);
      if (known.has(k)) continue;
      known.add(k);
      unions.push({ id: `implicit:${k}`, partners: [p.parents[0], p.parents[1]], type: 'partnership',
        date: '', place: '', endDate: '', implicit: true });
    }
    const sorted = [...unions].sort((a, b) => (a.date || '9999').localeCompare(b.date || '9999'));
    for (const u of sorted) for (const id of u.partners) {
      const p = people.get(id);
      p.unions.push(u);
      const other = u.partners.find(x => x !== id);
      if (!p.spouses.includes(other)) p.spouses.push(other);
    }
    childrenOf = new Map([...people.keys()].map(id => [id, []]));
    for (const p of people.values()) for (const par of p.parents) childrenOf.get(par).push(p.id);

    // families
    const fams = [];
    const byKey = new Map();
    const roles = (a, b) => (people.get(a).gender === 'female' && people.get(b).gender !== 'female') ? [b, a] : [a, b];
    for (const u of unions) {
      const [husb, wife] = roles(u.partners[0], u.partners[1]);
      const f = { id: u.id, husb, wife, children: [] };
      const mar = u.implicit ? undefined : eventOf(u.date, u.place);
      if (mar) f.marriage = mar;
      fams.push(f);
      byKey.set(pairKey(u.partners[0], u.partners[1]), f);
    }
    const famc = new Map();
    for (const c of people.values()) {
      if (c.parents.length >= 2) {
        const f = byKey.get(pairKey(c.parents[0], c.parents[1]));
        f.children.push(c.id); famc.set(c.id, f.id);
      } else if (c.parents.length === 1) {
        const par = c.parents[0];
        let f = byKey.get('solo:' + par);
        if (!f) {
          f = { id: 'solo:' + par, children: [] };
          f[people.get(par).gender === 'female' ? 'wife' : 'husb'] = par;
          fams.push(f); byKey.set('solo:' + par, f);
        }
        f.children.push(c.id); famc.set(c.id, f.id);
      }
    }
    const famsOf = new Map([...people.keys()].map(id => [id, []]));
    const order = [...fams].sort((a, b) => {
      const da = (unions.find(u => u.id === a.id) || {}).date || '9999';
      const db = (unions.find(u => u.id === b.id) || {}).date || '9999';
      return da.localeCompare(db);
    });
    for (const f of order) for (const id of [f.husb, f.wife]) if (id) famsOf.get(id).push(f.id);

    const indis = [...people.values()].map(p => {
      const r = { id: p.id, firstName: p.name, sex: p.gender === 'male' ? 'M' : p.gender === 'female' ? 'F' : 'U', fams: famsOf.get(p.id) };
      if (famc.has(p.id)) r.famc = famc.get(p.id);
      const b = eventOf(p.birthday); if (b) r.birth = b;          // boxes show name and lifetime only: no places
      const d = eventOf(p.deathday); if (d) r.death = d;
      return r;
    });
    return { indis, fams };
  }

  // ---------- loading ----------
  const CACHE_KEY = 'familytree:last-json';
  const cacheGet = () => { try { return localStorage.getItem(CACHE_KEY); } catch { return null; } };
  const cacheSet = text => { try { localStorage.setItem(CACHE_KEY, text); } catch { /* storage full or blocked */ } };

  // Data only comes from a JSON file the user uploads; the last upload is remembered.
  function loadInitial() {
    const cached = cacheGet();
    if (cached) {
      try { load(JSON.parse(cached)); return; } catch { /* fall through to the prompt */ }
    }
    view = ['start'];
    details.innerHTML = t('hint.start');
  }

  // Migration 0 -> 1: drops the obsolete `generation` field, and converts
  // `parents: [id, id]` to `father` / `mother` using each parent's gender.
  function migrateV0ToV1(data) {
    for (const p of data.people) delete p.generation;
    const gender = new Map(data.people.map(p => [p.id, p.gender]));
    let problems = 0;
    for (const p of data.people) {
      if (!Array.isArray(p.parents)) continue;
      const ordered = [...p.parents].sort((a, b) => (gender.get(a) ? 0 : 1) - (gender.get(b) ? 0 : 1));
      for (const id of ordered) {
        const g = gender.get(id);
        let slot = g === 'female' ? 'mother' : g === 'male' ? 'father' : null;
        if (!slot || p[slot]) {                 // unknown gender, or the slot is taken
          const free = !p.father ? 'father' : !p.mother ? 'mother' : null;
          if (slot && free) problems++;          // e.g. two fathers: placed in the free slot anyway
          slot = free;
        }
        if (slot) p[slot] = id; else problems++;
      }
      delete p.parents;
    }
    if (problems) console.warn(`${problems} parent link(s) could not be assigned cleanly to father/mother; please review.`);
  }

  // ---------- file versions ----------
  // Every saved file carries `version`. To change the format: bump CURRENT_VERSION and add MIGRATIONS[n],
  // a step that converts version n to n+1 in place. Any older file is migrated one step at a time.
  //   0  parents: [id, id], generation          (before files were versioned)
  //   1  father / mother, marriages[]           (before files were versioned)
  //   2  people + events
  const CURRENT_VERSION = 2;
  const MIGRATIONS = { 0: migrateV0ToV1, 1: migrateV1ToV2 };

  // Files written before versions existed have no `version`: tell them apart by their shape.
  function detectVersion(data) {
    if (data.version !== undefined) {
      if (!Number.isInteger(data.version) || data.version < 0) throw new Error(`invalid "version": ${JSON.stringify(data.version)}`);
      return data.version;
    }
    if (Array.isArray(data.events)) return 2;
    return data.people.some(p => 'parents' in p || 'generation' in p) ? 0 : 1;
  }

  function migrate(data) {
    if (!data || !Array.isArray(data.people)) throw new Error('JSON needs a non-empty "people" array');
    let v = detectVersion(data);
    if (v > CURRENT_VERSION) throw new Error(`file version ${v} is newer than this app supports (version ${CURRENT_VERSION})`);
    delete data.title;                           // the page title is fixed
    for (; v < CURRENT_VERSION; v++) MIGRATIONS[v](data);
    for (const e of data.events || []) {         // earlier version-2 files stored jobs as type "occupation"
      if (e.type === 'occupation') { e.type = 'career'; e.subtype = 'occupation'; }
    }
    data.version = CURRENT_VERSION;
  }

  function load(data) {
    migrate(data);
    const model = buildModel(data);
    graph = createModelGraph(model);
    for (const p of graph.problems) console.warn('Topola:', p.code, p.message);
    firstId = data.startPerson && people.has(data.startPerson) ? data.startPerson : model.indis[0].id;
    startId = firstId; baseGen = 0; collapsed = new Set(); selectedId = firstId; lastOrigin = null;
    fillPersonList();
    if (chart) chart.dispose();
    chart = createChart({ svg: chartG, config: chartConfig() });
    view = ['hint'];
    details.innerHTML = t('hint.person');
    refresh('fit');
    currentData = data;
  }

  function personLabel(p) {
    const y = (p.birthday || '').slice(0, 4);
    return `${p.name}${y ? ' (' + y + ')' : ''} · ${p.id}`;
  }
  function fillPersonList() {
    const dl = $('people-list');
    dl.innerHTML = '';
    gotoMap = new Map();
    for (const p of people.values()) {
      const label = personLabel(p);
      gotoMap.set(label, p.id);
      const add = list => { const o = document.createElement('option'); o.value = label; list.appendChild(o); };
      add(dl);
    }
  }
  let gotoMap = new Map();

  // ---------- chart ----------
  // "Heritage" palette (muted fills with darker accents), matching the page theme in style.css.
  const SEX_PALETTE = {
    male: { fill: '#dce8f2', accent: '#2f5d86' },
    female: { fill: '#f3dde0', accent: '#a04a5d' },
    unknown: { fill: '#ece7df', accent: '#6b6259' },
    'sex-family': { fill: '#ece7df', accent: '#2f2a26' },
  };
  const currentScheme = () => sexScheme(graph, SEX_PALETTE);
  // Marks the selected person (every copy of them, e.g. one per marriage) with a highlight.
  const selectionScheme = {
    id: 'selection',
    classifyPerson: ({ personId }) => (personId === selectedId ? 'selected-person' : undefined),
    getCss: scope => `
      ${scope} .person-region.selected-person { filter: drop-shadow(0 0 6px #c77d2e); }
      ${scope} .person-region.selected-person .background { stroke: #c77d2e !important; stroke-width: 4px !important; }`,
  };

  // Content of the box between two partners. Topola draws no box (and no symbol) for a family without
  // marriage date/place, so always show a symbol: ⚭ marriage, ⚯ partnership (also when only implied by shared children).
  function familyContent({ family, familyId }) {
    const u = unions.find(x => x.id === familyId);
    const m = family && family.marriage;
    const date = m ? topola.formatDateOrRange(m) : '';
    if (!u && !date) return { symbolLines: [] };      // single-parent "family": nothing to show
    const symbol = u && (u.implicit || u.type === 'partnership') ? '\u26AF' : '\u26AD';
    const lines = [date].filter(Boolean).map(text => ({ role: 'details', symbol: '', text }));
    if (lines.length) lines[0].symbol = symbol; else lines.push({ role: 'details', symbol, text: '' });
    return { symbolLines: lines };
  }

  function chartConfig() {
    return {
      graph,
      chart: 'hourglass',
      direction: 'down',                // ancestors above the start person
      expanders: true,
      animate: true,
      updateSvgSize: false,
      keyboard: true,
      nodePlugin: createDetailedNodePlugin({ model: graph, hideId: true, familyContent }),
      schemes: [currentScheme(), selectionScheme],
      onPersonClick: info => { baseGen = info.generation; collapsed = new Set(); showPerson(info.id, true); },
      onFamilyClick: info => showFamily(info.id),
      onExpanderClick: ({ nodeId, slot }) => {
        const key = expanderKey(nodeId, slot);
        collapsed.has(key) ? collapsed.delete(key) : collapsed.add(key);
        refresh('keep');
      },
      onLayout: layout => placeView(layout),
    };
  }

  function refresh(mode) {
    if (!chart) return;
    layoutMode = mode;
    chart.update({ startIndi: startId, baseGeneration: baseGen, collapsed });
  }

  $('reset').addEventListener('click', () => { startId = firstId; selectedId = firstId; baseGen = 0; collapsed = new Set(); refresh('fit'); });
  $('goto').addEventListener('change', e => {
    const id = gotoMap.get(e.target.value);
    if (!id) return;
    e.target.value = ''; e.target.blur();
    baseGen = 0; collapsed = new Set();
    showPerson(id, true);
  });
  $('file').addEventListener('change', async ev => {
    const f = ev.target.files[0];
    if (!f) return;
    try {
      const text = await f.text();
      load(JSON.parse(text));
      cacheSet(text);                      // reopen without a server next time
    } catch (e) { notify(t('err.invalidFile', { msg: e.message }), true); }
    ev.target.value = '';
  });

  // Import replaces the whole tree: no merging with what is shown now.
  $('gedcomFile').addEventListener('change', async ev => {
    const f = ev.target.files[0];
    ev.target.value = '';
    if (!f) return;
    if (currentData && !confirm(t('confirm.import'))) return;
    try {
      const { data, warnings, counts } = parseGedcom(await f.arrayBuffer());
      load(data);
      cacheSet(JSON.stringify(currentData));
      for (const w of warnings) console.warn('GEDCOM:', w);
      notify(t('toast.imported', { people: counts.people, unions: counts.unions }) +
        (warnings.length ? t('toast.importWarnings', { n: warnings.length }) : ''));
    } catch (e) { notify(t('err.importFailed', { msg: e.message }), true); }
  });

  function saveFile(name, text, type) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([text], { type }));
    a.download = name;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    notify(t('toast.downloaded', { name }));
  }
  $('download').addEventListener('click', () => {
    if (!currentData) { notify(t('toast.nothingDownload'), true); return; }
    saveFile('family.json', JSON.stringify({ version: CURRENT_VERSION, ...currentData }, null, 2) + '\n', 'application/json');
  });
  $('exportGedcom').addEventListener('click', () => {
    if (!currentData) { notify(t('toast.nothingExport'), true); return; }
    saveFile('family.ged', exportGedcom(currentData), 'text/plain;charset=utf-8');
  });

  // Remove settings (including the API key) left over from the removed JSONBin support.
  try { localStorage.removeItem('familytree:jsonbin'); localStorage.removeItem('familytree:dirty'); } catch { /* ignore */ }

  // Toast messages: successes fade after 4 s, errors stay until dismissed, `sticky` ones (progress) are removed by the caller.
  function notify(msg, isError = false, sticky = false) {
    const box = $('toasts');
    const toast = document.createElement('div');
    toast.className = 'toast' + (isError ? ' error' : '');
    toast.setAttribute('role', isError ? 'alert' : 'status');
    const text = document.createElement('span');
    text.textContent = msg;
    const x = document.createElement('button');
    x.type = 'button'; x.className = 'toast-close'; x.textContent = '\u00D7';
    x.setAttribute('aria-label', t('toast.dismiss'));
    x.addEventListener('click', () => toast.remove());
    toast.append(text, x);
    box.appendChild(toast);
    if (!isError && !sticky) setTimeout(() => toast.remove(), 4000);
    while (box.children.length > 4) box.firstElementChild.remove();
    return toast;
  }

  // ---------- editing ----------
  // Edits change `currentData` (the raw JSON), then the whole model is rebuilt via load().
  // Changes are kept in this browser's localStorage; "Download JSON" saves them to a file.
  const genders = () => [['male', t('gender.male')], ['female', t('gender.female')], ['', t('gender.unknown')]];
  const relTypes = () => [['marriage', typeLabel('marriage')], ['partnership', typeLabel('partnership')]];
  const DATE_RE = /^\d{4}(-\d{2}(-\d{2})?)?$/;
  const dateMsg = () => t('date.msg');

  const rawPerson = id => currentData && currentData.people.find(p => p.id === id);
  const rawMarriage = id => marriagesList.find(m => m.id === id) || null;
  const nextId = (prefix, taken) => { let n = taken.size + 1; while (taken.has(prefix + n)) n++; return prefix + n; };
  const nameOf = id => (people.get(id) || {}).name || id;
  function isAncestor(anc, id, seen = new Set()) {      // is `anc` an ancestor of `id` (by birth or adoption)?
    const p = people.get(id);
    if (!p || seen.has(id)) return false;
    seen.add(id);
    return [...p.parents, ...p.adoptiveParents].some(x => x === anc || isAncestor(anc, x, seen));
  }

  // ----- event helpers: all edits write events in `currentData`; derived fields are rebuilt by load() -----
  const eventList = () => currentData.events || (currentData.events = []);
  const nextEventId = () => nextId('e', new Set(eventList().map(e => e.id)));
  const hasRole = (e, role, id) => (e.participants || []).some(x => x.role === role && x.person === id);
  const findEvent = (type, role, id) => eventList().find(e => e.type === type && hasRole(e, role, id));
  const dropEvent = e => { currentData.events = eventList().filter(x => x !== e); };
  function setFields(e, f) {
    for (const k of ['date', 'place', 'value']) if (f[k]) e[k] = f[k]; else delete e[k];
  }
  // Creates, updates or removes the single event of `type` in which `id` has `role`.
  // `parts` are the participants to write; `keep` => extra participants of the old event to preserve; `empty` => delete it.
  function writeEvent(type, role, id, fields, parts, empty, keep) {
    let e = findEvent(type, role, id);
    if (empty) { if (e) dropEvent(e); return; }
    if (!e) { e = { id: nextEventId(), type }; eventList().push(e); }
    setFields(e, fields);
    e.participants = [...parts, ...(e.participants || []).filter(x => keep && keep(x))];
    const order = ['id', 'type', 'subtype', 'date', 'place', 'value', 'label', 'notes', 'union', 'participants'];   // tidy key order
    const copy = { ...e };
    for (const k of Object.keys(e)) delete e[k];
    for (const k of [...order, ...Object.keys(copy)]) if (k in copy && !(k in e)) e[k] = copy[k];
  }

  function commit(selectId) {
    load(currentData);
    cacheSet(JSON.stringify(currentData));
    if (selectId && people.has(selectId)) { baseGen = 0; collapsed = new Set(); showPerson(selectId, true); }
  }

  // Generic modal form. fields: {name,label,type:'text'|'select'|'person',value,options,required,placeholder}
  let formSubmit = null;
  // Fields may be dynamic: `label`/`options` can be functions of the current values, and `when(values)`
  // returning false disables the field (its value is then ignored).
  function openForm({ title, submit = t('btn.save'), fields, onSubmit }) {
    $('editTitle').textContent = title;
    $('editSubmit').textContent = submit;
    $('editMsg').textContent = '';
    const initial = Object.fromEntries(fields.map(f => [f.name, f.type === 'person' ? '' : (f.value || '')]));
    const labelOf = (f, v) => (typeof f.label === 'function' ? f.label(v) : f.label);
    const optionsOf = (f, v) => (typeof f.options === 'function' ? f.options(v) : f.options);
    const optionsHtml = (opts, sel) => opts.map(([v, l]) =>
      `<option value="${esc(v)}"${v === sel ? ' selected' : ''}>${esc(l)}</option>`).join('');
    $('editFields').innerHTML = fields.map(f => {
      const id = 'f_' + f.name;
      const lab = `<span class="lbl">${esc(labelOf(f, initial))}</span>${f.required ? ' <span class="req" aria-hidden="true">*</span>' : ''}`;
      let input;
      if (f.type === 'select') {
        input = `<select id="${id}">${optionsHtml(optionsOf(f, initial), f.value || '')}</select>`;
      } else if (f.type === 'person') {
        const p = people.get(f.value);
        input = `<input id="${id}" type="text" list="${f.list || 'people-list'}" autocomplete="off" placeholder="${esc(t('f.typeSearch'))}" value="${esc(p ? personLabel(p) : '')}"${f.required ? ' required' : ''}>`;
      } else {
        input = `<input id="${id}" type="text" autocomplete="off" value="${esc(f.value || '')}" placeholder="${esc(f.placeholder || '')}"${f.required ? ' required' : ''}>`;
      }
      return `<label${f.wide || f.type === 'person' ? ' class="wide"' : ''}>${lab}${input}</label>`;
    }).join('');
    // current raw values (disabled fields count as empty); person fields resolve to ids. strict => report unresolved people
    const collect = strict => {
      const v = {};
      for (const f of fields) {
        const el = $('f_' + f.name);
        const raw = el.disabled ? '' : el.value.trim();
        if (f.type === 'person') {
          const id = raw ? gotoMap.get(raw) : '';
          if (raw && !id && strict) return { error: t('err.pickFrom', { label: labelOf(f, v) }) };
          v[f.name] = id || '';
        } else v[f.name] = raw;
        if (strict && f.required && !el.disabled && !v[f.name]) return { error: t('err.required', { label: labelOf(f, v) }) };
      }
      return { values: v };
    };
    const dynamic = fields.some(f => f.when || typeof f.label === 'function' || typeof f.options === 'function');
    const refreshDynamic = () => {
      const v = collect(false).values;
      for (const f of fields) {
        const el = $('f_' + f.name);
        if (typeof f.options === 'function') {
          const opts = f.options(v), keep = opts.some(([x]) => x === el.value) ? el.value : opts[0][0];
          el.innerHTML = optionsHtml(opts, keep);
          v[f.name] = keep;
        }
        if (typeof f.label === 'function') el.parentElement.querySelector('.lbl').textContent = f.label(v);
        if (f.when) el.disabled = !f.when(v);
      }
    };
    if (dynamic) {
      refreshDynamic();
      $('editFields').oninput = $('editFields').onchange = refreshDynamic;
    } else $('editFields').oninput = $('editFields').onchange = null;
    formSubmit = () => { const r = collect(true); return r.error || onSubmit(r.values); };
    if (!$('editDialog').open) $('editDialog').showModal();
    const first = $('editFields').querySelector('input:not(:disabled), select:not(:disabled)');
    if (first) first.focus();
  }
  $('editForm').addEventListener('submit', e => {
    e.preventDefault();
    const err = formSubmit && formSubmit();
    if (err) $('editMsg').textContent = err; else $('editDialog').close();
  });
  $('editCancel').addEventListener('click', () => $('editDialog').close());

  // ----- people -----
  // "Add/Edit person" covers the base record only; everything that happens (birth, parents, death, ...) is an event.
  function personFields(p) {
    return [
      { name: 'surname', label: t('f.surname'), value: p.surname },
      { name: 'given', label: t('f.given'), value: p.given },
      { name: 'gender', label: t('f.gender'), type: 'select', options: genders(), value: p.gender || '' },
      { name: 'display', label: t('f.display'), value: p.display },
      { name: 'notes', label: t('f.notes'), wide: true, value: p.notes },
    ];
  }
  // Returns an error string or undefined.
  function validatePerson(id, v) {
    if (!v.surname && !v.given && !v.display) return t('err.needName');
  }
  // Writes form values into the raw person `target`. Events are not touched.
  function writePerson(target, v) {
    for (const k of ['surname', 'given', 'display', 'gender', 'notes']) if (v[k]) target[k] = v[k]; else delete target[k];
    delete target.name;
  }

  function addPerson() {
    openForm({
      title: t('dlg.addPerson'), submit: t('btn.add'), fields: personFields({}),
      onSubmit: v => {
        const data = currentData || { version: CURRENT_VERSION, people: [], events: [] };
        const prev = currentData;
        currentData = data;
        const id = nextId('p', new Set(data.people.map(x => x.id)));
        const err = validatePerson(id, v);
        if (err) { currentData = prev; return err; }
        const p = { id };
        data.people.push(p);
        writePerson(p, v);
        commit(p.id);
      },
    });
  }
  function editPerson(id) {
    const p = rawPerson(id);
    if (!p) return;
    openForm({
      title: t('dlg.editPerson'), fields: personFields(people.get(id)),
      onSubmit: v => {
        const err = validatePerson(id, v);
        if (err) return err;
        writePerson(p, v);
        commit(id);
      },
    });
  }
  function deletePerson(id) {
    const p = rawPerson(id);
    if (!p) return;
    if (currentData.people.length <= 1) { notify(t('toast.onlyPerson'), true); return; }
    const flat = people.get(id);
    const marr = marriagesList.filter(m => m.partners.includes(id)).length;
    const kids = [...people.values()].filter(x => x.parents.includes(id)).length;
    if (!confirm(t('confirm.deletePerson', { name: flat.name, marr, kids }))) return;
    const removedUnions = new Set(eventList().filter(e => e.type === 'union' && hasRole(e, 'partner', id)).map(e => e.id));
    const next = [...flat.parents, ...flat.adoptiveParents].find(x => rawPerson(x)) || currentData.people.find(x => x !== p).id;
    currentData.events = eventList().filter(e => {
      if (!(e.participants || []).some(x => x.person === id)) return !(e.type === 'separation' && removedUnions.has(e.union));
      if (e.type === 'union' || e.type === 'separation') return false;
      if (hasRole(e, 'parent', id)) {                          // a parent: the child's record stays
        e.participants = e.participants.filter(x => x.person !== id);
        return e.type !== 'adoption' || e.participants.some(x => x.role === 'parent');
      }
      return false;                                           // the person's own events
    });
    currentData.people = currentData.people.filter(x => x !== p);
    if (currentData.startPerson === id) delete currentData.startPerson;
    commit(next);
  }

  // ----- relations: union / separation events (parents are part of the birth event) -----
  // opts: { marriage (existing derived union to edit), vals (prefill) }
  function relationForm({ marriage = null, vals = {} } = {}) {
    if (!currentData || currentData.people.length < 2) { notify(t('toast.needTwo'), true); return; }
    const src = marriage || vals;
    const type = src.type || 'marriage';
    const rels = relTypes();
    const types = rels.some(([k]) => k === type) ? rels : [...rels, [type, typeLabel(type)]];
    openForm({
      title: t(marriage ? 'dlg.editRelation' : 'dlg.addRelation'), submit: t(marriage ? 'btn.save' : 'btn.add'),
      fields: [
        { name: 'a', label: t('f.person1'), type: 'person', required: true, value: marriage ? marriage.partners[0] : vals.a },
        { name: 'b', label: t('f.person2'), type: 'person', required: true, value: marriage ? marriage.partners[1] : vals.b },
        { name: 'type', label: t('f.type'), type: 'select', options: types, value: type },
        { name: 'date', label: t('f.date'), value: src.date, placeholder: 'YYYY-MM-DD' },
        { name: 'place', label: t('f.place'), value: src.place },
        { name: 'endDate', label: t('f.endDate'), value: src.endDate, placeholder: 'YYYY-MM-DD' },
      ],
      onSubmit: v => saveMarriage(marriage, v),
    });
  }

  // separation events that end union `u` (by `union` id, or by matching partners when no id is given)
  const separationsOf = u => eventList().filter(e => e.type === 'separation' &&
    (e.union === u.id || (!e.union && (e.participants || []).map(x => x.person).sort().join('|') === u.participants.map(x => x.person).sort().join('|'))));

  function saveMarriage(m, v) {
    if (v.a === v.b) return t('err.differentTwo');
    if (v.date && !(m && v.date === m.date) && !DATE_RE.test(v.date)) return dateMsg();
    if (v.endDate && !(m && v.endDate === m.endDate) && !DATE_RE.test(v.endDate)) return dateMsg();
    if (marriagesList.some(x => x !== m && pairKey(x.partners[0], x.partners[1]) === pairKey(v.a, v.b))) {
      return t('err.relExists');
    }
    const parts = [{ person: v.a, role: 'partner' }, { person: v.b, role: 'partner' }];
    let u = m && eventList().find(e => e.id === m.id);
    const seps = u ? separationsOf(u) : [];
    if (!u) { u = { id: nextEventId(), type: 'union' }; eventList().push(u); }
    u.subtype = v.type || 'marriage';
    setFields(u, v);
    u.participants = parts;
    const keys = ['id', 'type', 'subtype', 'date', 'place', 'value', 'label', 'notes', 'union', 'participants'];
    const copy = { ...u };
    for (const k of Object.keys(u)) delete u[k];
    for (const k of [...keys, ...Object.keys(copy)]) if (k in copy && !(k in u)) u[k] = copy[k];
    if (v.endDate) {
      const s = seps[0] || { id: nextEventId(), type: 'separation', subtype: 'divorce' };
      if (!seps[0]) eventList().push(s);
      s.date = v.endDate; s.union = u.id; s.participants = parts;
      seps.slice(1).forEach(dropEvent);
    } else seps.forEach(dropEvent);
    commit(v.a);
  }
  function deleteMarriage(id) {
    const m = rawMarriage(id);
    if (!m) return;
    if (!confirm(t('confirm.deleteMarriage', { a: nameOf(m.partners[0]), b: nameOf(m.partners[1]) }))) return;
    const u = eventList().find(e => e.id === id);
    separationsOf(u).forEach(dropEvent);
    dropEvent(u);
    commit(m.partners[0]);
  }

  // ----- add an event to a person -----
  // One entry per event type, mirroring the data model: which subtypes it has, which other people it
  // takes (and as which role), and which of value / label / place it needs. Fields it doesn't use are disabled.
  const eventForm = () => ({
    birth: { label: t('type.birth'), self: 'child', role: 'parent', people: [t('ev.parent1'), t('ev.parent2')], single: true, parentage: true },
    death: { label: t('type.death'), self: 'deceased', people: [], single: true },
    union: { label: t('type.union'), self: 'partner', role: 'partner', people: [t('ev.partner')], needPeople: 1,
      subtypes: [['marriage', typeLabel('marriage')], ['partnership', typeLabel('partnership')]] },
    separation: { label: t('type.separation'), self: 'partner', role: 'partner', people: [t('ev.formerPartner')], needPeople: 1,
      subtypes: [['divorce', typeLabel('divorce')], ['annulment', typeLabel('annulment')], ['breakup', typeLabel('breakup')]] },
    adoption: { label: t('type.adoption'), self: 'child', role: 'parent', people: [t('ev.adoptiveParent1'), t('ev.adoptiveParent2'), t('ev.adoptiveParent3')], needPeople: 1, parentage: true },
    career: { label: t('type.career'), self: 'person', people: [], needValue: true,
      subtypes: [['occupation', typeLabel('occupation')], ['education', typeLabel('education')]],
      value: v => v.subtype === 'education' ? t('ev.schoolDegree') : t('type.occupation') },
    move: { label: t('type.move'), self: 'person', people: [], needPlace: true, placeLabel: t('ev.movedTo') },
    custom: { label: t('type.custom'), self: 'person', people: [], label2: t('f.eventName'), value: t('f.details') },
  });
  const EVENT_KEY_ORDER = ['id', 'type', 'subtype', 'date', 'place', 'value', 'label', 'notes', 'union', 'participants'];

  // Add an event for person `id`, or (with `eventId`) edit that existing event, seen from `id`'s side.
  function addEvent(id, eventId = null) {
    if (!rawPerson(id)) return;
    const existing = eventId ? eventList().find(e => e.id === eventId) : null;
    if (eventId && !existing) return;
    const EF = eventForm();
    const ed = existing ? EF[existing.type] : null;
    const oldOthers = existing ? existing.participants.filter(x => x.role === ed.role && x.person !== id).map(x => x.person) : [];
    const def = v => EF[v.type] || EF.birth;
    const valueLabel = v => { const x = def(v).value; return (typeof x === 'function' ? x(v) : x) || t('f.value'); };
    const slot = i => ({
      name: 'p' + i, type: 'person',
      label: v => def(v).people[i] || t('f.otherPerson'),
      when: v => i < def(v).people.length,
    });
    openForm({
      title: existing ? t('dlg.editEvent', { kind: ed.label.toLowerCase(), name: nameOf(id) }) : t('dlg.addEvent', { name: nameOf(id) }),
      submit: t(existing ? 'btn.save' : 'btn.add'),
      fields: [
        { name: 'type', label: t('f.type'), type: 'select', value: existing ? existing.type : 'union',
          options: existing ? [[existing.type, ed.label]] : Object.entries(EF).map(([k, d]) => [k, d.label]) },
        { name: 'subtype', label: t('f.subtype'), type: 'select', value: existing ? existing.subtype : '',
          options: v => (def(v).subtypes || [['', '—']]), when: v => !!def(v).subtypes },
        { ...slot(0), value: oldOthers[0] }, { ...slot(1), value: oldOthers[1] }, { ...slot(2), value: oldOthers[2] },
        { name: 'label', label: t('f.eventName'), value: existing && existing.label, when: v => !!def(v).label2 },
        { name: 'value', label: v => valueLabel(v), value: existing && existing.value, when: v => !!def(v).value },
        { name: 'date', label: t('f.date'), placeholder: 'YYYY-MM-DD', value: existing && existing.date },
        { name: 'place', label: v => def(v).placeLabel || t('f.place'), value: existing && existing.place },
        { name: 'notes', label: t('f.notes'), wide: true, value: existing && existing.notes },
      ],
      onSubmit: v => {
        const d = def(v);
        const others = [v.p0, v.p1, v.p2].filter(Boolean);
        if (v.date && v.date !== (existing && existing.date) && !DATE_RE.test(v.date)) return dateMsg();
        if (d.needPeople && others.length < d.needPeople) return t('err.required', { label: d.people[0] });
        if (d.label2 && !v.label) return t('err.required', { label: d.label2 });
        if (d.needValue && !v.value) return t('err.required', { label: valueLabel(v) });
        if (d.needPlace && !v.place) return t('err.required', { label: d.placeLabel });
        if (new Set(others).size !== others.length) return t('err.differentPeople');
        if (others.includes(id)) return t('err.differentFromEdited');
        if (d.single && !existing && findEvent(v.type, d.self, id)) return t('err.alreadyHas', { kind: d.label.toLowerCase() });
        if (d.parentage) for (const x of others) if (isAncestor(id, x)) return t('err.loop', { name: nameOf(x), other: nameOf(id) });
        const e = { id: existing ? existing.id : nextEventId(), type: v.type };
        if (d.subtypes) e.subtype = v.subtype;
        for (const k of ['date', 'place', 'value', 'label', 'notes']) if (v[k]) e[k] = v[k];
        if (v.type === 'union' || v.type === 'separation') {
          const u = marriagesList.find(x => pairKey(x.partners[0], x.partners[1]) === pairKey(id, others[0]));
          if (v.type === 'union' && u && (!existing || u.id !== existing.id)) return t('err.unionExists');
          if (v.type === 'separation' && u) e.union = u.id;
        }
        // keep what the form doesn't show: surrogate/donor on a birth, and adoptive parents beyond the third
        const keep = existing ? existing.participants.filter(x => x.role === d.role && x.person !== id &&
          (NON_PARENT_SUBTYPES.has(x.subtype) || (d.parentage && oldOthers.indexOf(x.person) >= 3))) : [];
        e.participants = [{ person: id, role: d.self }, ...others.map(x => ({ person: x, role: d.role })), ...keep];
        const rec = Object.fromEntries(EVENT_KEY_ORDER.filter(k => k in e).map(k => [k, e[k]]));
        if (existing) { for (const k of Object.keys(existing)) delete existing[k]; Object.assign(existing, rec); }
        else eventList().push(rec);
        commit(id);
      },
    });
  }

  function deleteEvent(eventId) {
    const e = eventList().find(x => x.id === eventId);
    if (!e) return;
    const names = [...new Set(e.participants.map(x => nameOf(x.person)))].join(', ');
    const extra = e.type === 'birth' ? t('confirm.extraBirth') : e.type === 'union' ? t('confirm.extraUnion') : '';
    const kind = (eventForm()[e.type] ? eventForm()[e.type].label : e.type).toLowerCase();
    if (!confirm(t('confirm.deleteEvent', { kind, date: e.date ? ` (${e.date})` : '', names, extra }))) return;
    if (e.type === 'union') separationsOf({ id: e.id, participants: e.participants }).forEach(dropEvent);
    dropEvent(e);
    const keep = (e.participants.find(x => people.has(x.person)) || {}).person;
    commit(selectedId && people.has(selectedId) ? selectedId : keep);
  }

  // ----- buttons in the details panel -----
  const ebtn = (act, label, attrs = '', cls = '') => `<button type="button" class="btn ${cls}" data-act="${act}" ${attrs}>${label}</button>`;
  const personActionsHtml = id => `<div class="edit-actions top">
    ${ebtn('editPerson', t('btn.editPerson'), `data-id="${esc(id)}"`)}
    ${ebtn('deletePerson', t('btn.deletePerson'), `data-id="${esc(id)}"`, 'danger push-right')}</div>`;
  // A titled section of the details panel; `action` is an optional button shown at the right of the header.
  const sec = (title, body, action = '') =>
    `<section class="info-section"><div class="section-head"><h3>${title}</h3>${action}</div>${body}</section>`;
  function relationsHtml(p, link) {
    const items = [];
    for (const u of p.unions) {
      const other = link(u.partners.find(x => x !== p.id));
      if (u.implicit) {
        items.push(`<li>${t('rel.partner', { name: other })}<br><small>${esc(t('rel.noMarriage'))}</small></li>`);
        continue;
      }
      const bits = [u.date && esc(u.date), placeLink(u.place), u.endDate && esc(t('rel.ended', { date: u.endDate }))].filter(Boolean).join(' · ');
      items.push(`<li><div>${t('rel.with', { type: esc(typeLabel(u.type)), name: other })}${bits ? `<small>${bits}</small>` : ''}</div></li>`);
    }
    return items.length ? sec(esc(t('sec.relationships')), `<ul class="rel-list">${items.join('')}</ul>`) : '';
  }
  // Every event the person takes part in, oldest first; undated events follow in file order.
  // Inline SVG icons (stroke = the event colour), so they look the same on every system and never turn into emoji.
  const svgIcon = body => `<svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round">${body}</svg>`;
  const EV_ICONS = {
    birth: svgIcon('<path d="M12 3.5l2.6 5.3 5.9.9-4.25 4.1 1 5.8L12 16.8l-5.25 2.8 1-5.8L3.5 9.7l5.9-.9z"/>'),
    childbirth: svgIcon('<path d="M12 5v14M5 12h14"/>'),
    death: svgIcon('<path d="M12 3v18M6 9h12"/>'),
    union: svgIcon('<circle cx="9" cy="12" r="5"/><circle cx="15" cy="12" r="5"/>'),
    separation: svgIcon('<circle cx="6.5" cy="12" r="4"/><circle cx="17.5" cy="12" r="4"/>'),
    adoption: svgIcon('<path d="M12 20s-7.5-4.5-7.5-10A4.3 4.3 0 0 1 12 7.5 4.3 4.3 0 0 1 19.5 10c0 5.5-7.5 10-7.5 10z"/>'),
    education: svgIcon('<path d="M2.5 9.5L12 5l9.5 4.5L12 14z"/><path d="M6.5 11.8V16c0 1.2 2.5 2.5 5.5 2.5s5.5-1.3 5.5-2.5v-4.2"/>'),
    occupation: svgIcon('<rect x="3.5" y="8" width="17" height="11" rx="2"/><path d="M9 8V6a1.5 1.5 0 0 1 1.5-1.5h3A1.5 1.5 0 0 1 15 6v2M3.5 13.5h17"/>'),
    move: svgIcon('<path d="M4 12h15M13 6l6 6-6 6"/>'),
  };
  const EV_ICON_DEFAULT = svgIcon('<circle cx="12" cy="12" r="2.5"/>');
  function lifeEventsHtml(p, link) {
    const key = d => {                          // sortable form; free-text dates such as "about 1956" sort by their year
      if (/^\d{4}(-\d{2}(-\d{2})?)?$/.test(d)) return d + '0000-00-00'.slice(d.length);
      const y = /\d{4}/.exec(d);
      return y ? y[0] + '-00-00' : '9999';
    };
    const label = e => e.label || (e.subtype ? typeLabel(e.subtype) : typeLabel(e.type));
    // Age of this person at an event date, as text such as "age 31" or "age ~31"; '' if unknown or before birth.
    const ymd = d => {
      const m = /^(\d{4})(?:-(\d{2}))?(?:-(\d{2}))?$/.exec(d || '');
      if (m) return [+m[1], m[2] ? +m[2] : 0, m[3] ? +m[3] : 0, true];
      const y = /\d{4}/.exec(d || '');            // free text such as "about 1956": year only, approximate
      return y ? [+y[0], 0, 0, false] : null;
    };
    const ageAt = d => {
      const b = ymd(p.birthday), e = ymd(d);
      if (!b || !e) return '';
      let age = e[0] - b[0], exact = b[3] && e[3] && b[1] && e[1];
      if (exact) {                                // month known on both sides: subtract a year if the birthday hasn't come yet
        if (e[1] < b[1] || (e[1] === b[1] && b[2] && e[2] && e[2] < b[2])) age--;
        if (e[1] === b[1] && !(b[2] && e[2])) exact = false;   // same month, day unknown: could go either way
      }
      if (age < 0) return '';
      return (exact ? '' : '~') + t('tl.age', { n: age });
    };
    const rows = [];
    for (const e of (currentData && currentData.events) || []) {
      const mine = (e.participants || []).filter(x => x.person === p.id);
      if (!mine.length) continue;
      const role = mine[0].role;
      const others = r => (e.participants || []).filter(x => x.role === r && x.person !== p.id && people.has(x.person)).map(x => x.person);
      const hasPlace = !!(e.place);
      let text, kind = e.type;
      switch (e.type) {
        case 'birth':
          if (role === 'child') { if (!e.date && !hasPlace) continue; text = esc(t('tl.born')); }
          else { const c = others('child'); if (!c.length) continue; text = t('tl.childBorn', { names: c.map(link).join(', ') }); kind = 'childbirth'; }
          break;
        case 'death': text = esc(t('tl.died')); break;
        case 'union': text = t('tl.unionWith', { type: esc(typeLabel(e.subtype || 'partnership')), names: others('partner').map(link).join(', ') }); break;
        case 'separation': text = t('tl.sepFrom', { type: esc(typeLabel(e.subtype || 'separation')), names: others('partner').map(link).join(', ') }); break;
        case 'adoption':
          if (role === 'child') text = t('tl.adoptedBy', { names: others('parent').map(link).join(', ') });
          else text = t('tl.adoptedChild', { names: others('child').map(link).join(', ') });
          break;
        case 'career': kind = e.subtype === 'education' ? 'education' : 'occupation'; text = esc(t(kind === 'education' ? 'tl.graduation' : 'tl.occupation')); break;
        case 'move': text = esc(t('tl.moved')); break;
        default: text = esc(label(e));
      }
      // a parent's row for a child's birth/adoption is edited from the child's side
      const viewId = (e.type === 'birth' || e.type === 'adoption') && role === 'parent' ? (roleIds(e, 'child', people)[0] || p.id) : p.id;
      rows.push({ id: e.id, viewId, kind, date: e.date || '', age: kind === 'birth' ? t('tl.age', { n: 0 }) : ageAt(e.date), text, value: e.value, place: e.place, notes: e.notes });
    }
    const dated = rows.filter(r => r.date).sort((a, b) => key(a.date).localeCompare(key(b.date)));
    const items = [...dated, ...rows.filter(r => !r.date)].map((r, i) => `<li class="ev ev-${esc(r.kind)}${i < dated.length - 1 ? ' linked' : ''}${i === dated.length && dated.length ? ' undated-start' : ''}"><span class="ev-mark" title="${esc(typeLabel(r.kind))}" aria-hidden="true">${EV_ICONS[r.kind] || EV_ICON_DEFAULT}</span>
      <span class="ev-date">${r.age ? `<strong title="${esc(t('tl.ageTitle'))}">${r.age}</strong><small>${esc(r.date)}</small>` : r.date ? `<strong>${esc(r.date)}</strong>` : `<em>${esc(t('tl.dateUnknown'))}</em>`}</span>
      <div class="ev-body">${r.text}${r.value ? `<small>${esc(r.value)}</small>` : ''}${r.place ? `<small>${placeLink(r.place)}</small>` : ''}${r.notes ? `<small>${esc(r.notes)}</small>` : ''}</div>
      <span class="ev-actions">${ebtn('editEvent', '✎', `data-id="${esc(r.viewId)}" data-ev="${esc(r.id)}" title="${esc(t('btn.editEvent'))}" aria-label="${esc(t('btn.editEvent'))}"`, 'icon')}${ebtn('deleteEvent', '✕', `data-ev="${esc(r.id)}" title="${esc(t('btn.deleteEvent'))}" aria-label="${esc(t('btn.deleteEvent'))}"`, 'icon danger')}</span></li>`);
    return sec(esc(t('sec.lifeEvents')), (items.length ? `<ul class="timeline">${items.join('')}</ul>` : '') +
      ebtn('addEvent', esc(t('btn.addEvent')), `data-id="${esc(p.id)}"`, 'outline wide'));
  }
  $('addPersonFooter').addEventListener('click', addPerson);
  details.addEventListener('click', e => {
    const b = e.target.closest('button[data-act]');
    if (!b) return;
    const d = b.dataset;
    if (d.act === 'editPerson') editPerson(d.id);
    else if (d.act === 'deletePerson') deletePerson(d.id);
    else if (d.act === 'addEvent') addEvent(d.id);
    else if (d.act === 'editEvent') addEvent(d.id, d.ev);
    else if (d.act === 'deleteEvent') deleteEvent(d.ev);
    else if (d.act === 'editMarriage') relationForm({ marriage: rawMarriage(d.id) });
    else if (d.act === 'recordMarriage') relationForm({ vals: { a: d.a, b: d.b } });
    else if (d.act === 'deleteMarriage') deleteMarriage(d.id);
  });

  // ---------- pan & zoom ----------
  function applyTf() {
    viewport.style.transform = `translate(${tf.x}px, ${tf.y}px) scale(${tf.k})`;
  }
  viewport.style.transformOrigin = '0 0';

  // where the start person sits in the view: ancestors extend away from it
  const ANCHOR = { down: [0.5, 0.88], up: [0.5, 0.12], right: [0.88, 0.5], left: [0.12, 0.5] };

  function placeView(layout) {
    const [w, h] = layout.size;
    const [ox, oy] = layout.origin;
    const r = svg.getBoundingClientRect();
    const [ax, ay] = ANCHOR[layout.direction] || [0.5, 0.5];
    viewport.style.transition = 'none';
    if (layoutMode === 'fit' || !lastOrigin) {
      const fitK = Math.min(r.width / (w || 1), r.height / (h || 1)) * 0.95;
      if (fitK >= 0.8) {                        // whole tree fits: show all of it
        tf.k = Math.min(1, fitK);
        tf.x = (r.width - w * tf.k) / 2; tf.y = (r.height - h * tf.k) / 2;
      } else {                                  // big tree: readable size, start person near the edge
        tf.k = 0.8;
        tf.x = r.width * ax - ox * tf.k; tf.y = r.height * ay - oy * tf.k;
      }
    } else if (layoutMode === 'center') {
      tf.x = r.width * ax - ox * tf.k;
      tf.y = r.height * ay - oy * tf.k;
      viewport.style.transition = 'transform 500ms ease';
    } else {                                     // keep the start person where it is on screen
      tf.x += tf.k * (lastOrigin[0] - ox);
      tf.y += tf.k * (lastOrigin[1] - oy);
    }
    lastOrigin = [ox, oy];
    applyTf();
  }

  let drag = null, dragged = false;
  svg.addEventListener('pointerdown', e => {
    if (e.button !== 0) return;
    drag = { x: e.clientX, y: e.clientY, id: e.pointerId, active: false };
  });
  svg.addEventListener('pointermove', e => {
    if (!drag) return;
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
    if (!drag.active) {
      if (Math.hypot(dx, dy) < 5) return;
      drag.active = true; dragged = true;
      svg.setPointerCapture(drag.id);
      svg.classList.add('dragging');
      viewport.style.transition = 'none';
    }
    tf.x += dx; tf.y += dy;
    drag.x = e.clientX; drag.y = e.clientY;
    applyTf();
  });
  const endDrag = () => {
    drag = null;
    svg.classList.remove('dragging');
    setTimeout(() => { dragged = false; }, 0);
  };
  svg.addEventListener('pointerup', endDrag);
  svg.addEventListener('pointercancel', endDrag);
  // a drag must not count as a click on a person
  svg.addEventListener('click', e => { if (dragged) { e.stopPropagation(); e.preventDefault(); } }, true);
  svg.addEventListener('wheel', e => {
    e.preventDefault();
    const r = svg.getBoundingClientRect();
    const mx = e.clientX - r.left, my = e.clientY - r.top;
    const f = e.deltaY > 0 ? 1 / 1.12 : 1.12;
    const k = Math.min(4, Math.max(0.05, tf.k * f));
    tf.x = mx - (mx - tf.x) * (k / tf.k);
    tf.y = my - (my - tf.y) * (k / tf.k);
    tf.k = k;
    viewport.style.transition = 'none';
    applyTf();
  }, { passive: false });

  // ---------- details ----------
  function showPerson(id, recenter) {
    const p = people.get(id);
    if (!p) return;
    selectedId = id;
    view = ['person', id];
    if (recenter && id !== startId) { startId = id; refresh('center'); }
    else if (recenter) refresh('center');

    const kids = childrenOf.get(id).map(c => people.get(c));
    const siblings = [...people.values()].filter(o => o.id !== id && o.parents.some(x => p.parents.includes(x)));
    const link = i => `<a data-id="${esc(i)}">${esc(people.get(i).name)}</a>`;
    const links = ids => ids.map(link).join(', ');
    const yearOf = d => (String(d || '').match(/\d{4}/) || [''])[0];
    const by = yearOf(p.birthday), dy = yearOf(p.deathday);
    const years = by && dy ? `${by} – ${dy}` : by ? t('years.born', { y: by }) : dy ? t('years.died', { y: dy }) : '';
    const subtitle = years;
    const familyRows = [
      [t('fam.parents'), links(p.parents)],
      [t('fam.adoptedBy'), p.adoptions.map(a => `${links(a.parents)}${a.date ? ` <small>(${esc(a.date)})</small>` : ''}`).join('<br>')],
      [t('fam.siblings'), links(siblings.map(s => s.id))],
      [t('fam.children'), links(kids.map(k => k.id))],
      [t('fam.adoptedChildren'), links(adoptedChildrenOf.get(id) || [])],
    ].filter(r => r[1]);
    const dl = rs => `<dl>${rs.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('')}</dl>`;
    const known = new Set(['id', 'name', 'gender', 'birthday', 'birthplace', 'deathday', 'deathplace',
      'parents', 'notes', 'bio', 'unions', 'spouses', 'surname', 'given', 'display',
      'adoptiveParents', 'adoptions']);
    const extra = Object.entries(p).filter(([k]) => !known.has(k)).map(([k, v]) => [esc(k), esc(v)]);
    const notes = [p.notes, p.bio].filter(Boolean).map(t => `<p>${esc(t)}</p>`).join('') + (extra.length ? dl(extra) : '');

    const genderIcon = { male: ['\u2642', t('gender.male')], female: ['\u2640', t('gender.female')] }[p.gender];
    details.innerHTML = `${personActionsHtml(id)}
      <h2>${esc(p.name)}${genderIcon ? `&nbsp;<span class="gender ${esc(p.gender)}" role="img" aria-label="${genderIcon[1]}" title="${genderIcon[1]}">${genderIcon[0]}</span>` : ''}</h2>
      ${subtitle ? `<p class="subtitle">${subtitle}</p>` : ''}
      ${familyRows.length ? sec(esc(t('sec.family')), dl(familyRows)) : ''}
      ${relationsHtml(p, link)}
      ${lifeEventsHtml(p, link)}
      ${notes ? sec(esc(t('sec.notes')), notes) : ''}`;
    details.querySelectorAll('a[data-id]').forEach(a => a.addEventListener('click', () => {
      baseGen = 0; collapsed = new Set(); showPerson(a.dataset.id, true);
    }));
  }

  function showFamily(famId) {
    const u = unions.find(x => x.id === famId);
    if (!u) return;
    view = ['family', famId];
    const [a, b] = u.partners.map(id => people.get(id));
    const rows = [
      [t('f.type'), u.implicit ? esc(t('fam.implicit')) : esc(typeLabel(u.type))],
      [t('f.date'), esc(u.date || '')], [t('f.place'), placeLink(u.place)],
      [t('fam.ended'), esc(u.endDate || '')],
    ].filter(r => r[1]);
    const kids = [...new Set(childrenOf.get(u.partners[0]))].filter(c => people.get(c).parents.includes(u.partners[1]))
      .map(c => `<a data-id="${esc(c)}">${esc(people.get(c).name)}</a>`).join(', ');
    details.innerHTML = `<div class="edit-actions top">${u.implicit
        ? ebtn('recordMarriage', esc(t('btn.recordMarriage')), `data-a="${esc(u.partners[0])}" data-b="${esc(u.partners[1])}"`)
        : ebtn('editMarriage', esc(t('btn.editRelation')), `data-id="${esc(u.id)}"`)}
        ${u.implicit ? '' : ebtn('deleteMarriage', esc(t('btn.deleteRelation')), `data-id="${esc(u.id)}"`, 'danger push-right')}</div>
      <h2>${esc(a.name)}<br>&amp; ${esc(b.name)}</h2>
      ${sec(esc(t('sec.details')), `<dl>${rows.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('')}</dl>`)}
      ${kids ? sec(esc(t('sec.children')), `<p>${kids}</p>`) : ''}`;
    details.querySelectorAll('a[data-id]').forEach(el => el.addEventListener('click', () => {
      baseGen = 0; collapsed = new Set(); showPerson(el.dataset.id, true);
    }));
  }

  // switching language redraws the details panel in the new language
  i18n.onChange(() => {
    if (view[0] === 'person' && people.has(view[1])) showPerson(view[1], false);
    else if (view[0] === 'family' && unions.some(x => x.id === view[1])) showFamily(view[1]);
    else if (currentData) details.innerHTML = t('hint.person');
    else details.innerHTML = t('hint.start');
  });

  loadInitial();
})();
