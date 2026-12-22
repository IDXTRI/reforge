"use strict";
const files = JSON.parse(document.getElementById("data").textContent);
const $ = (q) => document.querySelector(q);
const el = (tag, props = {}, ...kids) => {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) {
    if (k === "class") e.className = v;
    else if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
    else if (k === "style") e.style.cssText = v;
    else e.setAttribute(k, v);
  }
  e.append(...kids.filter((x) => x !== null && x !== undefined));
  return e;
};
const many = (n, one, more = one + "s") => `${n.toLocaleString("en")} ${n === 1 ? one : more}`;
const KIND = {
  matches: { tone: "t-ok", mark: "M3 7h14v6H3z", say: "Matches on the tested inputs" },
  unchecked: { tone: "t-ask", mark: "M3 7h14v6H3z", say: "Could not be checked" },
  differs: { tone: "t-bad", mark: "M2 7h6.5L6.5 10l2 3H2zM18 7h-5.5l-2 3 2 3H18z", say: "Differs" },
};
const icon = (d) => {
  const s = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  s.setAttribute("viewBox", "0 0 20 20");
  s.setAttribute("aria-hidden", "true");
  const p = document.createElementNS("http://www.w3.org/2000/svg", "path");
  p.setAttribute("d", d);
  s.append(p);
  return s;
};

// A bar for a result: full, hollow or broken.
const bar = (d) => {
  const s = icon(d.mark);
  s.setAttribute("class", "bar-i");
  return s;
};

// A program of several files is shown file by file.
const place = (f, fn) => (fn.file ? `${f.title}/${fn.file}` : f.title);
const groups = files.flatMap((f) => {
  const names = [...new Set(f.functions.map((fn) => place(f, fn)))];
  return names.map((title) => ({ title, functions: f.functions.filter((fn) => place(f, fn) === title) }));
});
const all = files.flatMap((f) => f.functions.map((fn) => ({ file: f, fn, kind: KIND[fn.verdict] })));
// Not a mistake of the old program: an exe does not say where its tables end.
const OUTSIDE = "reading outside a table of the exe";
const count = (v) => all.filter((x) => x.fn.verdict === v).length;
let now = 0;

// ---- code colours
const WORDS = {
  C: "auto break case char const continue default do else enum extern for if int long register return short signed sizeof static struct switch typedef unsigned void while bool NULL",
  Rust: "as bool break const continue else enum false fn for if impl in let loop match mut pub ref return self struct true unsafe use where while None Some Option Vec",
  "machine code": "",
};
function paint(text, lang) {
  const words = new Set((WORDS[lang] || "").split(" "));
  const out = el("code");
  const re = lang === "machine code"
    ? /^( +)([a-z]+)|(\b0x[0-9A-Fa-f]+\b|\b\d+\b)|(^\w+:$)/gm
    : /(\/\*[^]*?\*\/|\/\/[^\n]*)|("(?:\\.|[^"\\\n])*"|b?'(?:\\.|[^'\\\n])')|(\b\d\w*(?:\.\d\w*)?)|([A-Za-z_]\w*)/g;
  let at = 0;
  const put = (c, s) => out.append(c ? el("span", { class: c }, s) : s);
  for (const m of text.matchAll(re)) {
    put("", text.slice(at, m.index));
    if (lang === "machine code") {
      if (m[2]) { put("", m[1]); put("k", m[2]); } else put(m[3] ? "n" : "c", m[0]);
    } else if (m[1]) put("c", m[0]);
    else if (m[2]) put("s", m[0]);
    else if (m[3]) put("n", m[0]);
    else put(words.has(m[4]) || /^u?int\d+_t$|^[iu](8|16|32|64|size)$/.test(m[4]) ? "k" : "", m[0]);
    at = m.index + m[0].length;
  }
  put("", text.slice(at));
  return out;
}

// ---- the page top
function header() {
  const ok = count("matches"), bad = count("differs"), n = all.length;
  const inputs = all.reduce((s, x) => s + (x.fn.outcome ? x.fn.outcome.agreed : 0), 0);
  const h = $("h1");
  h.append(el("em", {}, `${ok} of ${n}`), " functions match on every input we tried.");
  const lead = $(".lead");
  lead.append("Each function ran in its old and its new version on the same inputs, ", el("b", {}, many(inputs, "comparison")), " in all. ");
  lead.append(bad ? el("b", {}, `${many(bad, "function")} ${bad === 1 ? "gives" : "give"} a different answer. `) : "No difference was found. ");
  const rust = all.filter((x) => x.file.new_language === "Rust" && x.fn.new), raw = rust.filter((x) => x.fn.is_unsafe).length;
  if (rust.length) lead.append(`${rust.length - raw} of the ${rust.length} functions written in Rust need no unsafe code. `);
  lead.append(`${count("unchecked")} could not be checked, and each says why. Inputs where the old code itself has no defined meaning were set aside. This is a test, not a proof.`);

  const rack = $(".rack");
  let k = 0;
  for (const f of files) {
    const st = el("div", { class: "st" });
    f.functions.forEach((fn) => {
      const i = k++, d = KIND[fn.verdict];
      st.append(el("button", { class: d.tone, "data-i": i, title: `${fn.name}: ${d.say.toLowerCase()}`, "aria-label": `${fn.name}: ${d.say}`, style: `--k:${i}`,
        onclick: () => { show(i); $(".work").scrollIntoView(); } }, bar(d)));
    });
    rack.append(el("div", { class: "row" }, el("span", { title: f.title }, f.title), st));
  }
  rack.append(el("div", { class: "key" }, ...["matches", "unchecked", "differs"].map((v) =>
    el("span", { class: KIND[v].tone }, bar(KIND[v]), KIND[v].say))));
}

// ---- the list
function list(find = "") {
  const box = $(".list");
  box.replaceChildren();
  let k = 0;
  for (const f of groups) {
    const rows = [];
    for (const fn of f.functions) {
      const i = k++, d = KIND[fn.verdict];
      if (!`${f.title} ${fn.name} ${d.say}`.toLowerCase().includes(find.toLowerCase())) continue;
      rows.push(el("button", { class: `it ${d.tone}`, "data-i": i, "aria-current": i === now, onclick: () => show(i) },
        bar(d), el("span", {}, fn.name), el("i", { class: "sr" }, d.say)));
    }
    if (rows.length) box.append(el("div", { class: "gh" }, f.title), ...rows);
  }
  if (!box.children.length) box.append(el("p", { class: "none" }, "No function by that name."));
}

// ---- one function
function verdict(x) {
  const { fn, file } = x, o = fn.outcome;
  if (fn.verdict === "matches")
    return `The ${file.old_language} and the ${file.new_language} gave the same answer on ${many(o.agreed, "input")}` +
      (o.branches ? `, reaching ${o.branches_hit} of ${o.branches} branches.` : ".");
  if (fn.verdict === "differs")
    return `On ${o.differs.input}. Old: ${o.differs.old}. New: ${o.differs.new}.`;
  if (fn.stage === "rustc")
    return `This C has a memory mistake that the Rust compiler stops before the program can run. ${fn.reason.replace(/^rustc rejects it: /, "It says: ")}`;
  const r = fn.reason || "";
  return r[0].toUpperCase() + r.slice(1) + ".";
}
// `name` in a sentence becomes code.
const ticks = (s) => s.split("`").map((t, i) => (i % 2 ? el("code", {}, t) : t));

function show(i, quiet) {
  now = i;
  const x = all[i], { fn, file, kind } = x, o = fn.outcome;
  document.querySelectorAll("[data-i]").forEach((b) => b.setAttribute("aria-current", +b.dataset.i === i));
  if (!quiet) {
    const it = $(`.it[data-i="${i}"]`), box = $(".list");
    if (it) {
      const a = it.getBoundingClientRect(), b = box.getBoundingClientRect();
      if (a.top < b.top || a.bottom > b.bottom) box.scrollTop += a.top - b.top - b.height / 2;
    }
    history.replaceState(null, "", "#" + encodeURIComponent(`${file.title}/${fn.name}`));
  }
  const card = $(".card");
  card.className = `card ${kind.tone}`;
  const kids = [];
  const where = file.kind === "recover" ? `at address ${fn.line.toString(16)} in ${file.title}` : `${place(file, fn)}, line ${fn.line}`;
  kids.push(el("div", { class: "top" },
    el("div", {}, el("h2", {}, fn.name), el("p", {}, where)),
    el("div", { class: "step" },
      el("button", { "aria-label": "Previous function", onclick: () => move(-1) }, icon("M12 4l-6 6 6 6")),
      el("button", { "aria-label": "Next function", onclick: () => move(1) }, icon("M8 4l6 6-6 6")))));
  kids.push(el("div", { class: "said" }, el("b", {}, fn.stage === "rustc" ? "Rust will not accept this" : kind.say), el("p", {}, ...ticks(verdict(x)))));
  const code = (text, lang) => el("pre", { tabindex: "0" }, paint(text, lang));
  kids.push(el("div", { class: "plates" },
    el("section", { class: "plate", "aria-label": "Old code" }, el("h3", {}, `Old: ${file.old_language}`), code(fn.old, file.old_language)),
    el("div", { class: "weld", "aria-hidden": "true" },
      el("div", { class: "flat" }, el("div", { class: "run" }, el("div", {}, el("i", { class: "bead" }), el("i", { class: "heat" })))),
      el("i", { class: "near" })),
    el("section", { class: "plate", "aria-label": "New code" },
      el("h3", {}, `New: ${file.new_language}`, fn.is_unsafe ? el("i", {}, "uses unsafe") : null),
      fn.new ? code(fn.new, file.new_language)
        : el("p", { class: "say" }, "Nothing was written. This function is outside the part we support, and a wrong guess would be worse than none."))));
  if (o && (o.agreed || o.undefined.length)) {
    const f = [["Inputs compared", o.agreed.toLocaleString("en")]];
    if (o.branches) f.push(["Branches reached", `${o.branches_hit} of ${o.branches}`]);
    const set = o.undefined.reduce((s, u) => s + u.count, 0);
    if (set) f.push(["Inputs set aside", set.toLocaleString("en")]);
    if (o.leaks) f.push(["Inputs that leak memory", o.leaks.toLocaleString("en")]);
    kids.push(el("dl", { class: "facts" }, ...f.map(([a, b]) => el("div", {}, el("dt", {}, a), el("dd", {}, b)))));
  }
  const faults = o ? o.undefined.filter((u) => !u.what.startsWith(OUTSIDE)) : [];
  if (o && (faults.length || o.leaks)) {
    const li = faults.map((u) => {
      const did = u.stopped && !u.returned ? `The new code stopped safely${u.message ? `: ${u.message}` : ""}.`
        : u.stopped ? `The new code stopped on ${u.stopped} of ${u.stopped + u.returned} and answered the rest.`
        : u.returned ? "The new code gave an answer." : "";
      return el("li", {}, el("b", {}, ...ticks(u.what[0].toUpperCase() + u.what.slice(1))), "for example ", el("code", {}, u.input), el("small", {}, `${many(u.count, "input")}. ${did}`));
    });
    if (o.leaks) li.push(el("li", {}, el("b", {}, "Memory that is never freed"), "for example ", el("code", {}, o.leak_input), el("small", {}, many(o.leaks, "input") + ".")));
    kids.push(el("section", { class: "notes" }, el("h3", {}, "Mistakes found in the old code"),
      el("p", {}, "C gives no meaning to these inputs, so there is no right answer to compare with. They were set aside."), el("ul", {}, ...li)));
  }
  const more = [];
  const past = o && o.undefined.find((u) => u.what.startsWith(OUTSIDE));
  if (past) more.push(el("li", {}, el("b", {}, "Where its table ends is a guess"),
    `An exe does not say how long its tables are. ${many(past.count, "input")} read beyond the guessed end; there the new code gave the old answer only when it read the exe's own memory, so they are not counted.`));
  if (o && o.small) more.push(el("li", {}, el("b", {}, "Only small numbers were tried"), "Whole numbers up to 24, because larger ones take too long."));
  if (fn.is_unsafe) more.push(el("li", {}, el("b", {}, "Why it still uses unsafe"), fn.unsafe_why || "The way it uses pointers does not fit a safe type."));
  if (fn.assumes.length) more.push(el("li", {}, el("b", {}, "What the test assumed"), fn.assumes.join("; ") + "."));
  if (more.length) kids.push(el("section", { class: "notes" }, el("ul", {}, ...more)));
  kids.forEach((k, i) => k.style.setProperty("--i", i));
  card.replaceChildren(...kids);
}
// The weld warms up again beside the line you point at.
let frame = 0;
$(".card").addEventListener("pointermove", (e) => {
  if (e.pointerType !== "mouse") return;
  cancelAnimationFrame(frame);
  frame = requestAnimationFrame(() => {
    const weld = $(".weld"), b = $(".plates").getBoundingClientRect();
    const on = e.clientY > b.top && e.clientY < b.bottom && e.clientX > b.left && e.clientX < b.right;
    weld.classList.toggle("on", on);
    if (on) weld.lastChild.style.transform = `translateY(${e.clientY - b.top}px)`;
  });
});
$(".card").addEventListener("pointerleave", () => $(".weld").classList.remove("on"));
const move = (d) => show((now + d + all.length) % all.length);

header();
list();
const asked = decodeURIComponent(location.hash.slice(1));
const start = all.findIndex((x) => `${x.file.title}/${x.fn.name}` === asked);
show(Math.max(0, start), true);
list();
$(".side input").addEventListener("input", (e) => list(e.target.value.trim()));
addEventListener("keydown", (e) => {
  if (e.target.matches("input,pre") || e.ctrlKey || e.metaKey || e.altKey) return;
  if (e.key === "ArrowRight" || e.key === "j") move(1);
  if (e.key === "ArrowLeft" || e.key === "k") move(-1);
});
const theme = (t) => {
  document.documentElement.dataset.theme = t;
  $(".pill").textContent = t === "dark" ? "Light theme" : "Dark theme";
};
let kept = null;
try { kept = localStorage.getItem("reforge-theme"); } catch {}
theme(kept || "light");
$(".pill").addEventListener("click", () => {
  const t = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
  const go = () => theme(t);
  document.startViewTransition && !matchMedia("(prefers-reduced-motion: reduce)").matches ? document.startViewTransition(go) : go();
  try { localStorage.setItem("reforge-theme", t); } catch {}
});
