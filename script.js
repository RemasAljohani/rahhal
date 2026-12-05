'use strict';
/* ============================================================================
   شفرة رحّال — تعليمية فقط، غير مناسبة لحماية بيانات حقيقية.
   تدفق المفاتيح:  كلمة المرور ─PBKDF2(salt)→ المفتاح الرئيسي ─HKDF(info=RAHHAL-XX)→ مفتاح كل محطة
                    ─HKDF(info=RAHHAL-STEP|XX|خطوة)→ بايتات التحويل الخاصة بتلك الخطوة
   الحزمة المشفرة (بايتات):  [إصدار 1 بايت][salt 16][النص المشفر][MAC 32]
   ========================================================================== */

// ---------- 1) ثوابت وأدوات ----------
const MAX_STATIONS = 6, VERSION = 1, PBKDF2_ITER = 600000, CHUNK = 8160; // 8160 = أقصى ناتج HKDF-SHA256 لاستدعاء واحد (255×32)
const TE = new TextEncoder();
const TD = new TextDecoder('utf-8', { fatal: true }); // fatal: يرفض UTF-8 غير الصالح بدل عرض رموز مشوهة
const $ = id => document.getElementById(id);
const NS = 'http://www.w3.org/2000/svg';
const hexSp = b => Array.from(b, x => x.toString(16).padStart(2, '0').toUpperCase()).join(' ');
const toB64 = b => btoa(Array.from(b, x => String.fromCharCode(x)).join(''));
const fromB64 = s => {
  const c = s.replace(/\s+/g, '');
  if (!/^[A-Za-z0-9+/]+={0,2}$/.test(c) || c.length % 4) throw new Error('صيغة Base64 غير صالحة');
  return Uint8Array.from(atob(c), ch => ch.charCodeAt(0));
};
const fromHex = s => {
  const c = s.replace(/\s+/g, '');
  if (!/^([0-9a-f]{2})+$/i.test(c)) throw new Error('صيغة Hex غير صالحة');
  return Uint8Array.from(c.match(/../g), h => parseInt(h, 16));
};
const concat = (...a) => { const o = new Uint8Array(a.reduce((n, x) => n + x.length, 0)); let p = 0; for (const x of a) { o.set(x, p); p += x.length; } return o; };

// ---------- 2) اشتقاق المفاتيح (HKDF-SHA-256 + PBKDF2) ----------
// HKDF قياسي عبر Web Crypto. يشتق مفاتيح مستقلة من نفس المصدر بتغيير قيمة info فقط.
async function hkdf(ikm, salt, info, len) {
  const k = await crypto.subtle.importKey('raw', ikm, 'HKDF', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({ name: 'HKDF', hash: 'SHA-256', salt, info: TE.encode(info) }, k, len * 8));
}
// تيار بايتات أطول من 8160: نكرر HKDF بوسم chunk مختلف (لا نبتكر مولدًا عشوائيًا خاصًا).
async function expand(ikm, salt, info, len) {
  const out = new Uint8Array(len);
  for (let c = 0, o = 0; o < len; c++, o += CHUNK) out.set(await hkdf(ikm, salt, `${info}|chunk${c}`, Math.min(CHUNK, len - o)), o);
  return out;
}
// كلمة المرور البشرية ضعيفة العشوائية، فلا تدخل HKDF مباشرة: تمر أولًا بـ PBKDF2 البطيء بملح عشوائي.
async function deriveMaster(password, salt) {
  const k = await crypto.subtle.importKey('raw', TE.encode(password), 'PBKDF2', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: PBKDF2_ITER }, k, 256));
}

// ---------- 3) المحطات: fwd للتشفير و inv هو المعكوس الرياضي ----------
// k = بايتات مشتقة بـ HKDF. need(n) = عدد البايتات اللازمة لرسالة بطول n.
const inv256 = a => { for (let x = 1; x < 256; x += 2) if ((a * x) % 256 === 1) return x; };
const swapNib = v => ((v & 15) << 4) | (v >>> 4);
const hlA = k => ((k[0] | 1) === 1 ? 3 : (k[0] | 1)); // a فردي ⇒ له معكوس ضربي mod 256
function perm(k, n) { // Fisher–Yates؛ 4 بايتات لكل اختيار
  const p = Array.from({ length: n }, (_, i) => i), dv = new DataView(k.buffer, k.byteOffset, k.byteLength);
  for (let i = n - 1, t = 0; i > 0; i--, t++) { const j = dv.getUint32(4 * t) % (i + 1); [p[i], p[j]] = [p[j], p[i]]; }
  return p;
}
const STATIONS = {
  JD: { name: 'جدة', region: 'الغرب', algoAr: 'إزاحة البايتات المعيارية', op: 'Modular Byte Shift', desc: 'جمع إزاحة مشتقة لكل بايت (mod 256).', need: n => n,
    fwd: (b, k) => b.map((v, i) => (v + k[i]) & 255), inv: (b, k) => b.map((v, i) => (v - k[i] + 256) & 255) },
  MK: { name: 'مكة المكرمة', region: 'الغرب', algoAr: 'الخلط الثنائي XOR', op: 'XOR', desc: 'XOR مع قناع مشتق لكل بايت.', need: n => n,
    fwd: (b, k) => b.map((v, i) => v ^ k[i]), inv: (b, k) => b.map((v, i) => v ^ k[i]) },
  MD: { name: 'المدينة المنورة', region: 'الغرب', algoAr: 'إعادة الترتيب بالمفتاح', op: 'Keyed Transposition', desc: 'تبديل مواضع البايتات بتبديل مشتق (Fisher–Yates).', need: n => 4 * n,
    fwd: (b, k) => { const p = perm(k, b.length), o = new Uint8Array(b.length); p.forEach((s, i) => (o[i] = b[s])); return o; },
    inv: (b, k) => { const p = perm(k, b.length), o = new Uint8Array(b.length); p.forEach((s, i) => (o[s] = b[i])); return o; } },
  UL: { name: 'العُلا', region: 'الشمال', algoAr: 'تدوير البتات', op: 'Circular Bit Rotation', desc: 'تدوير بتات كل بايت يسارًا من 1 إلى 7.', need: n => n,
    fwd: (b, k) => b.map((v, i) => { const r = 1 + (k[i] % 7); return ((v << r) | (v >>> (8 - r))) & 255; }),
    inv: (b, k) => b.map((v, i) => { const r = 1 + (k[i] % 7); return ((v >>> r) | (v << (8 - r))) & 255; }) },
  HL: { name: 'حائل', region: 'الشمال', algoAr: 'التحويل التآلفي', op: 'Affine Byte Transformation', desc: '(a·x + b) mod 256 حيث a فردي.', need: () => 2,
    fwd: (b, k) => b.map(v => (hlA(k) * v + k[1]) & 255), inv: (b, k) => { const ai = inv256(hlA(k)); return b.map(v => (ai * (v - k[1] + 256)) & 255); } },
  TB: { name: 'تبوك', region: 'الشمال', algoAr: 'تبديل الأنصاف + XOR', op: 'Nibble Swap + XOR', desc: 'تبديل نصفي البايت ثم XOR بقناع.', need: n => n,
    fwd: (b, k) => b.map((v, i) => swapNib(v) ^ k[i]), inv: (b, k) => b.map((v, i) => swapNib(v ^ k[i])) },
  DR: { name: 'الدرعية', region: 'الوسط', algoAr: 'التحويل المتسلسل', op: 'Chained Byte Transformation', desc: 'كل بايت يُجمع مع ناتج السابق (IV مشتق). ليست CBC كاملة.', need: () => 1,
    fwd: (b, k) => { const o = new Uint8Array(b.length); b.forEach((v, i) => (o[i] = (v + (i ? o[i - 1] : k[0])) & 255)); return o; },
    inv: (b, k) => b.map((v, i) => (v - (i ? b[i - 1] : k[0]) + 256) & 255) },
  RY: { name: 'الرياض', region: 'الوسط', algoAr: 'الإزاحة الموزونة بالموضع', op: 'Position-Weighted Shift', desc: 'إزاحة تتناسب مع موضع البايت وقيمة salt.', need: () => 1,
    fwd: (b, k) => b.map((v, i) => (v + (i + 1) * (1 + (k[0] % 250))) & 255), inv: (b, k) => b.map((v, i) => (v - ((i + 1) * (1 + (k[0] % 250))) % 256 + 256) & 255) },
  // تعديل: QS الأصلية لا تستخدم المفتاح. أُضيف XOR بقيمة مشتقة من HKDF ليصبح لها مفتاح فرعي.
  QS: { name: 'القصيم', region: 'الوسط', algoAr: 'عكس الترتيب وقلب البتات', op: 'Reverse + NOT + derived XOR', desc: 'عكس الترتيب وقلب البتات (NOT) ثم XOR بقيمة مشتقة.', need: () => 1,
    fwd: (b, k) => { const n = b.length, o = new Uint8Array(n); for (let i = 0; i < n; i++) o[i] = (~b[n - 1 - i] & 255) ^ k[0]; return o; },
    inv: (b, k) => { const n = b.length, o = new Uint8Array(n); for (let i = 0; i < n; i++) o[n - 1 - i] = ~(b[i] ^ k[0]) & 255; return o; } },
};
const PRESETS = { west: ['JD', 'MK', 'MD'], north: ['UL', 'HL', 'TB'], center: ['DR', 'RY', 'QS'] };

// ---------- 4) المحرك ----------
// 'inv' يمر بالمحطات بالترتيب المعاكس مع الاحتفاظ برقم الخطوة الأصلي عند الاشتقاق، ويطبق المعكوس الرياضي لكل محطة.
async function run(bytes, route, master, salt, dir) {
  const idx = route.map((_, i) => i); if (dir === 'inv') idx.reverse();
  const keys = {}, steps = []; let cur = bytes;
  for (const i of idx) {
    const c = route[i], S = STATIONS[c];
    keys[c] ??= await hkdf(master, salt, 'RAHHAL-' + c, 32); // مفتاح مستقل لكل محطة
    const k = await expand(keys[c], salt, `RAHHAL-STEP|${c}|${i}`, S.need(cur.length)); // يتغير بالخطوة وبالـ salt
    cur = S[dir](cur, k);
    steps.push({ title: `${dir === 'fwd' ? 'محطة' : 'العودة من محطة'} ${i + 1}: ${S.name}`, code: c, algo: `${dir === 'fwd' ? S.algoAr : 'عكس: ' + S.algoAr} • HKDF info: RAHHAL-${c}`, bytes: cur, from: i });
  }
  return { out: cur, steps };
}
// وسم سلامة HMAC-SHA-256 بمفتاح مستقل (info=RAHHAL-MAC)، ويغطي رمز المسار والملح والنص المشفر.
async function macOf(master, salt, routeCode, ct) {
  const key = await crypto.subtle.importKey('raw', await hkdf(master, salt, 'RAHHAL-MAC', 32), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign', 'verify']);
  return { key, data: concat(TE.encode(`RAHHAL|v${VERSION}|${routeCode}|`), salt, ct) };
}
async function encryptBytes(text, password, route) {
  const salt = crypto.getRandomValues(new Uint8Array(16)); // ملح فريد لكل رسالة
  const master = await deriveMaster(password, salt);
  const { out, steps } = await run(TE.encode(text), route, master, salt, 'fwd');
  const m = await macOf(master, salt, route.join('-'), out);
  const mac = new Uint8Array(await crypto.subtle.sign('HMAC', m.key, m.data));
  return { packet: concat(Uint8Array.of(VERSION), salt, out, mac), steps };
}
async function decryptBytes(packet, password, route) {
  if (packet.length < 49 || packet[0] !== VERSION) throw new Error('الحمولة غير صالحة أو إصدارها غير مدعوم');
  const salt = packet.slice(1, 17), ct = packet.slice(17, -32), mac = packet.slice(-32);
  const master = await deriveMaster(password, salt);
  const m = await macOf(master, salt, route.join('-'), ct);
  // التحقق قبل أي فك: يكشف المفتاح الخاطئ أو المسار الخاطئ أو العبث
  if (!(await crypto.subtle.verify('HMAC', m.key, mac, m.data))) throw new Error('فشل التحقق من السلامة: المفتاح أو المسار خاطئ، أو الحمولة معدّلة');
  const { out, steps } = await run(ct, route, master, salt, 'inv');
  try { return { text: TD.decode(out), steps }; } catch { throw new Error('الناتج ليس UTF-8 صالحًا'); }
}

// ---------- 5) الحالة والمسار (تحقق صارم) ----------
let route = ['JD', 'MK', 'MD'], format = 'base64', busy = false;
function parseRoute(code) {
  if (!/^[A-Z]{2}(-[A-Z]{2}){0,5}$/.test(code)) throw new Error('رمز المسار غير صالح، المثال: JD-MK-MD (حتى 6 محطات)');
  const r = code.split('-'), bad = r.find(c => !STATIONS[c]);
  if (bad) throw new Error('محطة غير معروفة: ' + bad);
  return r;
}

// ---------- 6) خريطة السعودية (تقريبية/تخطيطية) ----------
// [خط العرض، خط الطول]. DR وRY متقاربتان جدًا فأُزيحتا بصريًا قليلًا فقط.
const CITIES = { JD: [21.54, 39.17], MK: [21.39, 39.86], MD: [24.47, 39.61], UL: [26.61, 37.92], HL: [27.52, 41.70], TB: [28.38, 36.57], DR: [24.73, 46.57], RY: [24.71, 46.68], QS: [26.33, 43.97] };
const LABEL_END = new Set(['JD', 'DR', 'MD']); // أسماء تُكتب على يسار علامتها لتفادي التداخل مع جاراتها
const NUDGE = { DR: [-7, -5], RY: [7, 5] };
const OUTLINE = [[34.95, 29.35], [36.07, 29.2], [37.5, 30.0], [38.0, 30.5], [39.2, 32.1], [40.0, 31.0], [42.1, 31.1], [44.7, 29.2], [46.4, 29.1], [47.5, 28.95], [48.4, 28.55], [48.6, 27.8], [49.6, 27.0], [50.1, 26.4], [50.3, 25.4], [50.8, 24.75], [51.6, 24.25], [52.0, 23.0], [55.2, 22.7], [55.0, 20.0], [52.0, 19.0], [48.2, 18.2], [46.0, 17.3], [43.5, 17.4], [42.6, 16.9], [42.6, 17.8], [41.8, 19.0], [40.9, 20.3], [39.8, 21.4], [39.2, 21.5], [38.1, 24.1], [36.5, 26.0], [35.2, 28.0]];
const proj = ([lat, lon], code) => { const n = NUDGE[code] || [0, 0]; return [(lon - 34) * 27 + n[0], (32.5 - lat) * 30 + n[1]]; };
const svg = (tag, attrs, parent) => { const e = document.createElementNS(NS, tag); for (const k in attrs) e.setAttribute(k, attrs[k]); parent && parent.append(e); return e; };

function buildMap() {
  const m = $('map');
  svg('path', { d: 'M' + OUTLINE.map(p => proj([p[1], p[0]]).join(',')).join('L') + 'Z', class: 'ksa' }, m);
  svg('polyline', { id: 'map-route', class: 'map-route', points: '' }, m);
  const badges = svg('g', { id: 'map-badges' }, m);
  for (const [code, ll] of Object.entries(CITIES)) {
    const [x, y] = proj(ll, code);
    const g = svg('g', { class: 'city', tabindex: 0, role: 'button', 'aria-label': 'إضافة ' + STATIONS[code].name + ' إلى المسار' }, m);
    svg('circle', { cx: x, cy: y, r: 6 }, g);
    const t = svg('text', { x: x + (LABEL_END.has(code) ? -9 : 9), y: y + 4, 'text-anchor': LABEL_END.has(code) ? 'end' : 'start' }, g);
    t.textContent = STATIONS[code].name;
    g.onclick = () => addStation(code);
    g.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); addStation(code); } };
  }
  const camel = svg('g', { id: 'camel', class: 'camel' }, m);
  svg('use', { href: '#camel-sym', x: -14, y: -22, width: 28, height: 21 }, camel);
  camel.style.transform = 'translate(40px,40px)';
}
function renderMap() {
  const pts = route.map((c, i) => proj(CITIES[c], c));
  $('map-route').setAttribute('points', pts.map(p => p.join(',')).join(' '));
  const b = $('map-badges'); b.replaceChildren();
  pts.forEach((p, i) => { const g = svg('g', {}, b); svg('circle', { cx: p[0], cy: p[1] - 15, r: 8, class: 'badge' }, g); svg('text', { x: p[0], y: p[1] - 11.5, 'text-anchor': 'middle', class: 'badge-t' }, g).textContent = i + 1; });
  if (pts[0]) $('camel').style.transform = `translate(${pts[0][0]}px,${pts[0][1]}px)`;
}
const sleep = ms => new Promise(r => setTimeout(r, matchMedia('(prefers-reduced-motion: reduce)').matches ? 0 : ms));
async function moveCamel(order) { // الجمل يتبع المسار الفعلي: ذهابًا في التشفير وعكسًا في الفك
  for (const i of order) { const p = proj(CITIES[route[i]], route[i]); $('camel').style.transform = `translate(${p[0]}px,${p[1]}px)`; await sleep(550); }
}

// ---------- 7) واجهة المسار ----------
function el(tag, cls, txt) { const n = document.createElement(tag); if (cls) n.className = cls; if (txt !== undefined) n.textContent = txt; return n; }
function renderStations() {
  const grid = $('stations-grid'); grid.replaceChildren();
  for (const [code, S] of Object.entries(STATIONS)) {
    const b = el('button', 'st-card'); b.type = 'button'; b.onclick = () => addStation(code);
    const top = el('div', 'st-top'); top.append(el('span', 'code ltr', code), el('b', '', S.name), el('small', '', S.region));
    b.append(top, el('div', 'st-algo', S.algoAr), el('p', 'small', S.desc));
    grid.append(b);
  }
}
function renderRoute() {
  const box = $('active-route'); box.replaceChildren();
  $('route-count').textContent = `${route.length} / ${MAX_STATIONS}`;
  $('route-code').value = route.join('-');
  if (!route.length) box.append(el('p', 'small', 'المسار فارغ — اختر محطة أو رحلة جاهزة.'));
  route.forEach((c, i) => {
    const chip = el('div', 'chip'); chip.append(el('span', 'num', i + 1), el('b', '', STATIONS[c].name), el('span', 'ltr small', `(${c})`));
    const mv = (d, t, l) => { const b = el('button', 'mini', t); b.type = 'button'; b.title = l; b.onclick = () => moveStation(i, d); return b; };
    if (i > 0) chip.append(mv(-1, '→', 'تقديم'));
    if (i < route.length - 1) chip.append(mv(1, '←', 'تأخير'));
    const rm = el('button', 'mini', '✕'); rm.type = 'button'; rm.title = 'حذف'; rm.onclick = () => { route.splice(i, 1); renderRoute(); };
    chip.append(rm); box.append(chip);
  });
  renderMap();
}
function addStation(c) { if (route.length >= MAX_STATIONS) return toast(`الحد الأقصى ${MAX_STATIONS} محطات`, '⚠️'); route.push(c); renderRoute(); }
function moveStation(i, d) { const j = i + d; if (j < 0 || j >= route.length) return; [route[i], route[j]] = [route[j], route[i]]; renderRoute(); }
function setFormat(f) { format = f; $('fmt-base64').classList.toggle('on', f === 'base64'); $('fmt-hex').classList.toggle('on', f === 'hex'); }

// ---------- 8) التنفيذ ----------
async function process(mode) {
  if (busy) return;
  const pass = $('secret-key').value, text = $('input-text').value;
  if (!pass) return toast('أدخل المفتاح السري', '🔑');
  if (!route.length) return toast('اختر محطة واحدة على الأقل', '🧭');
  busy = true; document.querySelectorAll('.act').forEach(b => (b.disabled = true));
  setStatus('جارٍ اشتقاق المفاتيح (PBKDF2 ← HKDF)…', '');
  try {
    let result, order;
    if (mode === 'encrypt') {
      result = await encryptBytes(text, pass, route);
      order = route.map((_, i) => i);
    } else {
      if (!text.trim()) throw new Error('الصق النص المشفر أولًا');
      result = await decryptBytes(format === 'hex' ? fromHex(text) : fromB64(text.trim()), pass, route);
      order = route.map((_, i) => i).reverse();
    }
    await moveCamel(order);
    const out = mode === 'encrypt' ? (format === 'hex' ? hexSp(result.packet) : toB64(result.packet)) : result.text;
    $('output-text').value = out; $('output-text').className = mode === 'encrypt' ? 'enc' : 'dec';
    setStatus(mode === 'encrypt' ? `تم التشفير • ${result.packet.length} بايت (إصدار + salt + نص + MAC) • ${route.join('-')}` : 'تم التحقق من السلامة واسترجاع النص ✓', 'ok');
    renderTrace(result.steps, mode === 'encrypt' ? 'رحلة الذهاب (تشفير)' : 'رحلة العودة (فك التشفير)');
  } catch (e) { $('output-text').value = ''; setStatus(e.message || 'حدث خطأ', 'err'); toast(e.message, '❌'); }
  finally { busy = false; document.querySelectorAll('.act').forEach(b => (b.disabled = false)); }
}
function setStatus(msg, cls) { const s = $('status'); s.textContent = msg; s.className = 'status ' + cls; }
function renderTrace(steps, label) {
  $('trace-section').hidden = false; $('trace-label').textContent = label;
  const box = $('trace'); box.replaceChildren();
  steps.forEach((s, i) => {
    const row = el('div', 'trace-row' + (i === steps.length - 1 ? ' last' : ''));
    const l = el('div', 'tr-l'); l.append(el('span', 'code ltr', s.code));
    const t = el('div'); t.append(el('b', '', s.title), el('small', 'ltr', s.algo)); l.append(t);
    const hx = hexSp(s.bytes), cut = s.bytes.length > 16 ? hexSp(s.bytes.slice(0, 16)) + ` … (+${s.bytes.length - 16}B)` : hx;
    row.append(l, el('code', 'ltr hexv', cut || '(فارغ)')); box.append(row);
  });
}

// ---------- 9) أدوات ----------
let toastT;
function toast(msg, icon = '✨') { $('toast').textContent = `${icon} ${msg}`; $('toast').classList.add('show'); clearTimeout(toastT); toastT = setTimeout(() => $('toast').classList.remove('show'), 3200); }
const ALPHA = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'; // 32 رمزًا ⇒ 5 بت لكل رمز، دون انحياز لأن 256 يقبل القسمة على 32
function generateKey() { // 25 رمزًا = 125 بت من CSPRNG (وليس Math.random)
  const b = crypto.getRandomValues(new Uint8Array(25)); return Array.from(b, x => ALPHA[x & 31]).join('').match(/.{5}/g).join('-');
}
async function copy(text, msg) { try { await navigator.clipboard.writeText(text); toast(msg, '📋'); } catch { toast('تعذّر النسخ، انسخ يدويًا', '⚠️'); } }

// ---------- 10) التهيئة ----------
document.addEventListener('DOMContentLoaded', () => {
  if (!window.crypto || !crypto.subtle) { setStatus('المتصفح لا يدعم Web Crypto (افتح الملف من متصفح حديث)', 'err'); return; }
  buildMap(); renderStations(); renderRoute(); setFormat('base64');
  document.querySelectorAll('[data-preset]').forEach(b => (b.onclick = () => { route = [...PRESETS[b.dataset.preset]]; renderRoute(); }));
  $('route-random').onclick = () => { const k = Object.keys(STATIONS), n = 3 + Math.floor(Math.random() * 2); route = Array.from({ length: n }, () => k[crypto.getRandomValues(new Uint32Array(1))[0] % k.length]); renderRoute(); };
  $('route-clear').onclick = () => { route = []; renderRoute(); $('trace-section').hidden = true; };
  $('route-copy').onclick = () => route.length && copy(route.join('-'), 'نُسخ رمز المسار');
  $('route-code').onchange = e => { try { route = parseRoute(e.target.value.trim().toUpperCase()); toast('تم استيراد المسار', '✅'); } catch (err) { toast(err.message, '❌'); } renderRoute(); };
  $('fmt-base64').onclick = () => setFormat('base64'); $('fmt-hex').onclick = () => setFormat('hex');
  $('key-gen').onclick = () => { $('secret-key').value = generateKey(); toast('وُلّد مفتاح عشوائي (125 بت). شاركه مع القافلة بقناة آمنة منفصلة', '🔑'); };
  $('key-toggle').onclick = () => { const i = $('secret-key'), s = i.type === 'password'; i.type = s ? 'text' : 'password'; $('key-toggle').textContent = s ? 'إخفاء' : 'إظهار'; };
  $('btn-enc').onclick = () => process('encrypt'); $('btn-dec').onclick = () => process('decrypt');
  $('btn-copy').onclick = () => $('output-text').value && copy($('output-text').value, 'نُسخت النتيجة');
  $('btn-swap').onclick = () => { if ($('output-text').value) { $('input-text').value = $('output-text').value; toast('نُقلت النتيجة إلى الإدخال', '⇅'); } };
  $('btn-clear').onclick = () => { $('input-text').value = ''; $('output-text').value = ''; setStatus('', ''); };
});
