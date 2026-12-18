// GEDCOM import: turns the bytes of a .ged file into a new family tree in the viewer's event format (version 2).
// Port of tools/gedcom_to_json.py. Exposes two globals:
//   parseGedcom(arrayBuffer) -> { data, warnings, counts }   (import: always builds a new tree)
//   exportGedcom(data)       -> GEDCOM 5.5.1 text            (export: data is the viewer's event format, version 2)
(function () {
  'use strict';

  const MONTHS = Object.fromEntries(['JAN', 'FEB', 'MAR', 'APR', 'MAY', 'JUN', 'JUL', 'AUG', 'SEP', 'OCT', 'NOV', 'DEC'].map((m, i) => [m, i + 1]));
  const unescapeAt = s => s.replace(/@@/g, '@');

  // ---------- decoding ----------
  // UTF-16 (BOM), UTF-8, or Windows-1252 for old ANSI exports. ANSEL is not supported.
  function decode(buf) {
    const b = new Uint8Array(buf);
    if (b[0] === 0xFF && b[1] === 0xFE) return new TextDecoder('utf-16le').decode(b);
    if (b[0] === 0xFE && b[1] === 0xFF) return new TextDecoder('utf-16be').decode(b);
    try { return new TextDecoder('utf-8', { fatal: true }).decode(b); } catch { return new TextDecoder('windows-1252').decode(b); }
  }

  // ---------- parsing ----------
  const LINE = /^(\d+)\s+(?:(@[^@]+@)\s+)?(\S+)(?:\s(.*))?$/;
  const first = (n, tag) => n.children.find(c => c.tag === tag) || null;
  const all = (n, tag) => n.children.filter(c => c.tag === tag);
  const val = (n, tag) => { const c = first(n, tag); return c ? c.value : ''; };

  // Returns the level-0 records. Handles BOM, CRLF, CONC/CONT and lines without a level number.
  function parseRecords(text) {
    text = text.replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n');
    const records = [], stack = [];
    for (const raw of text.split('\n')) {
      const m = LINE.exec(raw);
      if (!m) {
        if (raw.trim() && stack.length) stack[stack.length - 1].value += '\n' + raw;   // raw continuation line
        continue;
      }
      const level = +m[1], xref = m[2] || null, tag = m[3].toUpperCase(), value = m[4] || '';
      if ((tag === 'CONC' || tag === 'CONT') && stack.length) {
        while (stack.length > level) stack.pop();
        if (stack.length) stack[stack.length - 1].value += (tag === 'CONT' ? '\n' : '') + value;
        continue;
      }
      const node = { level, xref, tag, value, children: [] };
      while (stack.length && stack[stack.length - 1].level >= level) stack.pop();
      (stack.length ? stack[stack.length - 1].children : records).push(node);
      stack.push(node);
    }
    return records;
  }

  // ---------- field conversion ----------
  // '12 MAR 1900' -> '1900-03-12'; 'MAR 1900' -> '1900-03'; '1900' -> '1900'; otherwise null.
  function iso(s) {
    const m = /^(?:(\d{1,2})\s+)?(?:([A-Za-z]{3})\s+)?(\d{3,4})$/.exec(s.trim());
    if (!m) return null;
    const [, day, monName, year] = m;
    let mon = 0;
    if (monName) { mon = MONTHS[monName.toUpperCase()]; if (!mon) return null; }
    if (day && !mon) return null;
    let out = year.padStart(4, '0');
    if (mon) {
      out += '-' + String(mon).padStart(2, '0');
      if (day) out += '-' + day.padStart(2, '0');
    }
    return out;
  }

  const WORDS = { BEF: 'before', AFT: 'after', ABT: 'about', EST: 'about', CAL: 'about', FROM: 'from', TO: 'until' };
  function convertDate(s) {
    s = unescapeAt(s || '').trim();
    if (!s) return '';
    const exact = iso(s);
    if (exact) return exact;
    const up = s.toUpperCase();
    let m = /^(?:BET|FROM)\s+(.+?)\s+(?:AND|TO)\s+(.+)$/.exec(up);
    if (m) {
      const a = iso(m[1]), b = iso(m[2]);
      if (a && b) return `${a} \u2013 ${b}`;
    }
    m = /^(BEF|AFT|ABT|EST|CAL|FROM|TO)\s+(.+)$/.exec(up);
    if (m) {
      const d = iso(m[2]);
      if (d) return `${WORDS[m[1]]} ${d}`;
    }
    return s.toLowerCase();                          // unknown form: keep as text
  }

  const NAMED = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: ' ' };
  const decodeEntities = s => s.replace(/&(?:#(\d+)|#x([0-9a-f]+)|([a-z]+));/gi, (all, dec, hex, name) => {
    if (name) return NAMED[name.toLowerCase()] ?? all;
    const cp = dec ? +dec : parseInt(hex, 16);
    try { return String.fromCodePoint(cp); } catch { return all; }
  });

  // HTML (sometimes escaped twice) -> plain text. Done with string operations only; nothing is parsed as HTML.
  function cleanText(s) {
    s = unescapeAt(s);
    for (let i = 0; i < 3; i++) {
      const t = decodeEntities(s);
      if (t === s) break;
      s = t;
    }
    s = s.replace(/<br\s*\/?>|<\/p>|<\/div>|<\/li>/gi, '\n');
    s = s.replace(/<[^>]+>/g, '');
    s = s.replace(/[ \t]+/g, ' ');
    return s.replace(/\n\s*\n+/g, '\n').trim();
  }

  function personName(indi) {
    const n = first(indi, 'NAME');
    let given = '', surname = '';
    if (n) {
      given = unescapeAt(val(n, 'GIVN')).trim();
      surname = unescapeAt(val(n, 'SURN')).trim();
      if (!given && !surname) {
        const raw = unescapeAt(n.value);
        const m = /^([^\/]*)\/([^\/]*)\/(.*)$/.exec(raw);      // "Given /Surname/ Suffix"
        given = (m ? [m[1], m[3]].map(x => x.trim()).filter(Boolean).join(' ') : raw).trim();
        surname = m ? m[2].trim() : '';
      }
    }
    return { given, surname };
  }

  // [date, place] of a BIRT / DEAT / MARR style node.
  const eventOf = node => node ? [convertDate(val(node, 'DATE')), unescapeAt(val(node, 'PLAC')).trim()] : ['', ''];

  const EXTRA_EVENTS = { CHR: 'Christened', BAPM: 'Baptised', BURI: 'Buried', IMMI: 'Immigrated',
    EMIG: 'Emigrated', NATI: 'Nationality', TITL: 'Title' };

  // Other events (baptism, burial, ...) and married names become lines in the person's notes.
  function extraLines(indi) {
    const lines = [];
    const marnm = indi.children.filter(c => c.tag === 'NAME').flatMap(n => all(n, '_MARNM'))
      .map(c => unescapeAt(c.value).trim()).filter(Boolean);
    if (marnm.length) lines.push('Married name: ' + [...new Set(marnm)].join(', '));
    for (const e of indi.children) {
      let label;
      if (e.tag === 'EVEN') {
        label = unescapeAt(val(e, 'TYPE')).trim();
        if (!label || label.toUpperCase() === 'MARR') continue;   // marriages come from the FAM records
      } else if (EXTRA_EVENTS[e.tag]) label = EXTRA_EVENTS[e.tag];
      else continue;
      const [date, place] = eventOf(e);
      const free = unescapeAt(e.value).trim();
      const parts = [date, place, free.toUpperCase() !== 'Y' ? free : ''].filter(Boolean);
      lines.push(parts.length ? `${label}: ${parts.join(', ')}` : label);
    }
    return lines;
  }

  // ---------- conversion ----------
  function convert(records) {
    const warnings = [];
    const indis = new Map(records.filter(r => r.tag === 'INDI' && r.xref).map(r => [r.xref, r]));
    const fams = new Map(records.filter(r => r.tag === 'FAM' && r.xref).map(r => [r.xref, r]));
    const gender = new Map();
    for (const [x, r] of indis) {
      const sex = val(r, 'SEX').toUpperCase();
      gender.set(x, sex === 'M' ? 'male' : sex === 'F' ? 'female' : '');
    }
    const sid = x => x.replace(/^@|@$/g, '');
    const partnersOf = f => ['HUSB', 'WIFE'].flatMap(tag => all(f, tag)).map(p => p.value).filter(v => indis.has(v));

    // parents come from the family a person is a child of; chosen by the partners' SEX, not the HUSB / WIFE tags
    const father = new Map(), mother = new Map();
    for (const [fx, f] of fams) {
      const partners = partnersOf(f);
      let dad = partners.find(p => gender.get(p) === 'male') || null;
      let mom = partners.find(p => gender.get(p) === 'female') || null;
      for (const p of partners.filter(p => p !== dad && p !== mom)) {   // unknown gender: fill whichever slot is free
        if (!dad && p !== mom) dad = p;
        else if (!mom && p !== dad) mom = p;
      }
      if (partners.length === 2 && (!dad || !mom)) {
        warnings.push(`family ${sid(fx)}: partners ${sid(partners[0])} and ${sid(partners[1])} have the same gender; parents not assigned`);
        dad = mom = null;
      }
      for (const c of all(f, 'CHIL')) {
        if (!indis.has(c.value)) continue;
        if (dad && !father.has(c.value)) father.set(c.value, dad);
        if (mom && !mother.has(c.value)) mother.set(c.value, mom);
      }
    }

    const people = [], events = [];
    const ev = (type, participants, fields) => {
      const e = { id: 'e' + (events.length + 1), type };
      for (const [k, v] of Object.entries(fields || {})) if (v) e[k] = v;
      e.participants = participants;
      events.push(e);
      return e;
    };

    for (const [x, r] of indis) {
      const id = sid(x);
      const { given, surname } = personName(r);
      const p = { id };
      if (surname) p.surname = surname;
      if (given || !surname) p.given = given || 'Unknown';
      if (gender.get(x)) p.gender = gender.get(x);
      const notes = all(r, 'NOTE').filter(n => n.value.trim()).map(n => cleanText(n.value));
      notes.push(...extraLines(r));
      const joined = notes.filter(Boolean).join('\n');
      if (joined) p.notes = joined;
      people.push(p);

      const [bd, bp] = eventOf(first(r, 'BIRT'));
      const parents = [father.get(x), mother.get(x)].filter(Boolean);
      if (bd || bp || parents.length) {
        ev('birth', [{ person: id, role: 'child' }, ...parents.map(q => ({ person: sid(q), role: 'parent' }))], { date: bd, place: bp });
      }
      const [dd, dp] = eventOf(first(r, 'DEAT'));
      if (dd || dp) ev('death', [{ person: id, role: 'deceased' }], { date: dd, place: dp });
      for (const [tag, subtype] of [['OCCU', 'occupation'], ['EDUC', 'education']]) {
        const done = new Set();
        for (const n of all(r, tag)) {
          const [date, place] = eventOf(n);
          const value = unescapeAt(n.value).trim();
          const free = value.toUpperCase() === 'Y' ? '' : value;
          if (!free && !date && !place) continue;
          const k = [free, date, place].join('|');
          if (done.has(k)) continue;
          done.add(k);
          ev('career', [{ person: id, role: 'person' }], { subtype, value: free, date, place });
        }
      }
    }

    for (const [fx, f] of fams) {
      const partners = partnersOf(f);
      if (partners.length !== 2 || partners[0] === partners[1]) continue;
      const rank = { male: 0, female: 1, '': 2 };
      const [a, b] = [...partners].sort((m, n) => rank[gender.get(m)] - rank[gender.get(n)]);
      const parts = [a, b].map(q => ({ person: sid(q), role: 'partner' }));
      const marr = first(f, 'MARR');
      const [date, place] = eventOf(marr);
      const u = ev('union', parts, { subtype: marr ? 'marriage' : 'partnership', date, place });
      let end = eventOf(first(f, 'DIV'))[0];
      if (!end) {                                       // "Separation" events carry the end date
        for (const e of all(f, 'EVEN')) {
          if (['separation', 'divorce'].includes(unescapeAt(val(e, 'TYPE')).trim().toLowerCase())) end = convertDate(val(e, 'DATE'));
        }
      }
      if (end) ev('separation', parts, { subtype: 'divorce', date: end, union: u.id });
    }

    const unions = events.filter(e => e.type === 'union').length;
    return { data: { version: 2, people, events }, warnings, counts: { people: people.length, unions } };
  }

  // ---------- export ----------
  const MON = ['JAN', 'FEB', 'MAR', 'APR', 'MAY', 'JUN', 'JUL', 'AUG', 'SEP', 'OCT', 'NOV', 'DEC'];
  const gedDate = raw => {
    const s = String(raw || '').trim();
    if (!s) return '';
    const one = x => {
      const m = /^(\d{4})(?:-(\d{2})(?:-(\d{2}))?)?$/.exec(x.trim());
      if (!m || (m[2] && !MON[+m[2] - 1])) return null;
      return [m[3] ? String(+m[3]) : '', m[2] ? MON[+m[2] - 1] : '', m[1]].filter(Boolean).join(' ');
    };
    const exact = one(s);
    if (exact) return exact;
    let m = /^(.+?)\s+\u2013\s+(.+)$/.exec(s);
    if (m && one(m[1]) && one(m[2])) return `BET ${one(m[1])} AND ${one(m[2])}`;
    m = /^(before|after|about|from|until)\s+(.+)$/i.exec(s);
    if (m && one(m[2])) return `${{ before: 'BEF', after: 'AFT', about: 'ABT', from: 'FROM', until: 'TO' }[m[1].toLowerCase()]} ${one(m[2])}`;
    return `(${s})`;                                  // free text: GEDCOM date phrase
  };

  const NOT_PARENTS = new Set(['surrogate', 'donor']);
  const label = t => { const s = String(t).replace(/_/g, ' '); return s.charAt(0).toUpperCase() + s.slice(1); };

  window.exportGedcom = data => {
    const people = (data && data.people) || [], events = (data && data.events) || [];
    const byId = new Map(people.map(p => [p.id, p]));

    // xrefs: keep ids that are valid GEDCOM pointers, otherwise number them
    const used = new Set(), xref = new Map();
    for (const p of people) {
      let x = /^[A-Za-z0-9_]{1,18}$/.test(p.id) ? p.id : 'I' + (xref.size + 1);
      while (used.has(x)) x += '_';
      used.add(x); xref.set(p.id, x);
    }
    let famCount = 0;
    const newFamXref = () => { let x; do x = 'F' + (++famCount); while (used.has(x)); used.add(x); return x; };

    // ----- families: from unions, and from the parents of each birth / adoption -----
    const fams = new Map();                            // sorted member ids -> family
    const famOf = ids => {
      const key = [...ids].sort().join('|');
      if (!fams.has(key)) fams.set(key, { xref: newFamXref(), members: [...ids], unions: [], seps: [], children: [] });
      return fams.get(key);
    };
    const unionFam = new Map();                        // union event id -> family
    const partnersOf = e => [...new Set((e.participants || []).filter(x => x.role === 'partner' && byId.has(x.person)).map(x => x.person))];
    for (const e of events) {
      if (e.type !== 'union') continue;
      const ps = partnersOf(e);
      if (ps.length !== 2) continue;
      const f = famOf(ps);
      f.unions.push(e); unionFam.set(e.id, f);
    }
    for (const e of events) {
      if (e.type !== 'separation') continue;
      const ps = partnersOf(e);
      const f = unionFam.get(e.union) || (ps.length === 2 && fams.get([...ps].sort().join('|')));
      if (f) f.seps.push(e);
    }
    const parentsOf = e => [...new Set((e.participants || []).filter(x => x.role === 'parent' && byId.has(x.person) && !NOT_PARENTS.has(x.subtype)).map(x => x.person))];
    const birthOf = new Map(), birthFam = new Map(), adoptions = new Map();
    for (const e of events) {
      if (e.type !== 'birth' && e.type !== 'adoption') continue;
      const c = ((e.participants || []).find(x => x.role === 'child' && byId.has(x.person)) || {}).person;
      if (!c) continue;
      const parents = parentsOf(e).filter(x => x !== c).slice(0, e.type === 'birth' ? 2 : 3);
      if (e.type === 'birth') {
        if (birthOf.has(c)) continue;                  // first birth event wins, as in the viewer
        birthOf.set(c, e);
      }
      if (!parents.length) continue;
      const f = famOf(parents);
      if (!f.children.includes(c)) f.children.push(c);
      if (e.type === 'birth') birthFam.set(c, f);
      else { if (!adoptions.has(c)) adoptions.set(c, []); adoptions.get(c).push({ e, f }); }
    }

    // ----- output -----
    const out = [];
    const put = (level, tag, value = '') => {         // handles @ escaping, line breaks (CONT) and long lines (CONC)
      String(value).split(/\r?\n/).forEach((ln, i) => {
        const cps = Array.from(ln);
        for (let j = 0; j === 0 || j < cps.length; j += 200) {
          const text = cps.slice(j, j + 200).join('').replace(/@/g, '@@');
          const first = i === 0 && j === 0;
          out.push(`${first ? level : level + 1} ${first ? tag : (j === 0 ? 'CONT' : 'CONC')}${text ? ' ' + text : ''}`);
        }
      });
    };
    const ptr = (level, tag, id) => out.push(`${level} ${tag} @${id}@`);   // pointers are not escaped
    const detail = (level, e) => {
      if (e.date) put(level, 'DATE', gedDate(e.date));
      if (e.place) put(level, 'PLAC', e.place);
      if (e.notes) put(level, 'NOTE', e.notes);
    };
    const eventTag = (level, tag, e, value = '') => { put(level, tag, value); detail(level + 1, e); };

    put(0, 'HEAD');
    put(1, 'SOUR', 'FamilyTreeViewer');
    put(1, 'GEDC'); put(2, 'VERS', '5.5.1'); put(2, 'FORM', 'LINEAGE-LINKED');
    put(1, 'CHAR', 'UTF-8');

    const famsOfPerson = new Map();
    for (const f of fams.values()) for (const m of f.members) {
      if (!famsOfPerson.has(m)) famsOfPerson.set(m, []);
      famsOfPerson.get(m).push(f);
    }

    for (const p of people) {
      out.push(`0 @${xref.get(p.id)}@ INDI`);
      const given = (p.given || '').trim(), surname = (p.surname || '').trim();
      put(1, 'NAME', given || surname ? `${given} /${surname}/`.trim() : (p.display || p.id));
      if (given) put(2, 'GIVN', given);
      if (surname) put(2, 'SURN', surname);
      if (p.gender === 'male') put(1, 'SEX', 'M'); else if (p.gender === 'female') put(1, 'SEX', 'F');

      const birth = birthOf.get(p.id);
      if (birth && (birth.date || birth.place || birth.notes)) eventTag(1, 'BIRT', birth);
      for (const e of events) {
        const mine = (e.participants || []).filter(x => x.person === p.id);
        if (!mine.length) continue;
        const role = mine[0].role;
        if (e.type === 'death' && role === 'deceased') {
          if (e.date || e.place || e.notes) eventTag(1, 'DEAT', e); else put(1, 'DEAT', 'Y');
        } else if (e.type === 'occupation' || (e.type === 'career' && (e.subtype || 'occupation') === 'occupation')) eventTag(1, 'OCCU', e, e.value || '');
        else if (e.type === 'career' && e.subtype === 'education') eventTag(1, 'EDUC', e, e.value || '');
        else if (e.type === 'move') eventTag(1, 'RESI', e);
        else if (['birth', 'death', 'adoption', 'union', 'separation'].includes(e.type)) continue;
        else {                                         // custom or unknown event
          put(1, 'EVEN', e.value || ''); put(2, 'TYPE', e.label || label(e.subtype || e.type)); detail(2, e);
        }
      }
      for (const { e, f } of adoptions.get(p.id) || []) {
        put(1, 'ADOP'); detail(2, e); ptr(2, 'FAMC', f.xref); put(3, 'ADOP', 'BOTH');
      }
      if (p.notes) put(1, 'NOTE', p.notes);
      if (birthFam.has(p.id)) { ptr(1, 'FAMC', birthFam.get(p.id).xref); put(2, 'PEDI', 'birth'); }
      for (const { f } of adoptions.get(p.id) || []) { ptr(1, 'FAMC', f.xref); put(2, 'PEDI', 'adopted'); }
      for (const f of famsOfPerson.get(p.id) || []) ptr(1, 'FAMS', f.xref);
    }

    const rank = id => ({ male: 0, female: 1 }[(byId.get(id) || {}).gender] ?? 2);
    for (const f of fams.values()) {
      out.push(`0 @${f.xref}@ FAM`);
      const m = [...f.members].sort((a, b) => rank(a) - rank(b));
      if (m.length === 1) ptr(1, rank(m[0]) === 1 ? 'WIFE' : 'HUSB', xref.get(m[0]));
      else { ptr(1, 'HUSB', xref.get(m[0])); ptr(1, 'WIFE', xref.get(m[1])); }
      for (const c of f.children) ptr(1, 'CHIL', xref.get(c));
      for (const u of f.unions) {
        if (u.subtype === 'marriage') eventTag(1, 'MARR', u, u.date || u.place || u.notes ? '' : 'Y');
        else if (u.subtype === 'partnership') { if (u.date || u.place || u.notes) { put(1, 'EVEN'); put(2, 'TYPE', 'Partnership'); detail(2, u); } }
        else { put(1, 'EVEN'); put(2, 'TYPE', label(u.subtype || 'union')); detail(2, u); }
      }
      for (const s of f.seps) {
        if (s.subtype === 'divorce') { if (s.date || s.place || s.notes) eventTag(1, 'DIV', s); else put(1, 'DIV', 'Y'); }
        else { put(1, 'EVEN'); put(2, 'TYPE', label(s.subtype || 'separation')); detail(2, s); }
      }
    }
    put(0, 'TRLR');
    return out.join('\r\n') + '\r\n';
  };

  window.parseGedcom = buf => {
    const records = parseRecords(decode(buf));
    if (!records.some(r => r.tag === 'INDI')) throw new Error('no INDI records found: is this a GEDCOM file?');
    return convert(records);
  };
})();
