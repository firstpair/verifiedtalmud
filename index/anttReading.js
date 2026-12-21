// Reading notation for the generated Lean bridge. The caller keeps p.code
// unchanged for copying, source line numbers and the checked-source tab.
// This module is pure and uses no network, evaluation or HTML construction.
const brackets = new Map([
  ["(", ")"],
  ["{", "}"],
  ["⦃", "⦄"],
]);
const forms = new Map([
  ["Nat-mul", "·"],
  ["Nat-pow", "^"],
  ["Nat-add", "+"],
  ["Nat-sub", "−"],
  ["Nat-div", "/"],
  ["Nat-mod", "%"],
  ["Nat-beq", "=="],
  ["Bool-or", "∨ᵇ"],
  ["Bool-and", "∧ᵇ"],
  ["Nat-ble", "≤ᵇ"],
  ["Andᵖ", "∧ᵖ"],
  ["Orᵖ", "∨ᵖ"],
  ["Iffᵖ", "↔ᵖ"],
]);
const bin = new Map([
  ["◌≡◌", "≡"],
  ["◌<◌", "<"],
  ["◌≤◌", "≤"],
  ["◌>◌", ">"],
  ["◌≥◌", "≥"],
  ["◌↔◌", "↔"],
  ["◌∨₁◌", "∨₁"],
]);
const open = new Set(["(", "{", "⦃"]);
const close = new Set([...brackets.values()]);
const nil = { kind: "nil", text: "[]" };

function parseTerms(code) {
  const stack = [{ nodes: [] }];
  for (const token of code.matchAll(
    /[(){}⦃⦄;,]|"(?:[^"\\\n]|\\.)*"|[^\s(){}⦃⦄;,"]+/gu,
  )) {
    const s = token[0];
    if (open.has(s)) {
      stack.push({ left: s, nodes: [] });
    } else if (close.has(s)) {
      const group = stack.pop();
      if (!group || brackets.get(group.left) !== s)
        throw Error("Unbalanced AnTT input");
      stack.at(-1).nodes.push(group);
    } else {
      stack.at(-1).nodes.push(s);
    }
  }
  if (stack.length !== 1) throw Error("Unclosed AnTT group");
  return stack[0].nodes;
}

function character(digits) {
  const value = Number(digits);
  if (
    !/^[0-9]+$/.test(digits) ||
    value > 0x10ffff ||
    (value >= 0xd800 && value <= 0xdfff)
  )
    return null;
  return { kind: "char", value: String.fromCodePoint(value) };
}

function quote(value) {
  // Controls, bidi overrides and separators stay visible as escapes. Keep
  // every combining mark, final letter, and space in the original order.
  return JSON.stringify(value).replace(
    /[\u007f-\u009f\u061c\u200b-\u200f\u2028-\u202e\u2066-\u2069\ufeff]/g,
    (c) => "\\u{" + c.codePointAt(0).toString(16) + "}",
  );
}

function view(x) {
  if (typeof x === "string") return x;
  if (x.kind === "word") return quote(x.value);
  if (x.kind === "char") return "char " + quote(x.value);
  if (x.kind === "chars") return "chars " + quote(x.value);
  if (x.kind === "list") return "[" + x.value.join(", ") + "]";
  if (x.kind === "words") return "[" + x.value.map(quote).join(", ") + "]";
  return x.text;
}

function chain(head, tail) {
  if (head?.kind === "char" && (tail === nil || tail?.kind === "chars")) {
    return { kind: "chars", value: head.value + (tail.value ?? "") };
  }
  if (head?.kind === "word" && (tail === nil || tail?.kind === "words")) {
    return { kind: "words", value: [head.value, ...(tail.value ?? [])] };
  }
  return null;
}

function spaced(parts) {
  return parts
    .map((p, i) => {
      const v = view(p);
      if (
        i &&
        p?.kind === "group" &&
        parts[i - 1]?.kind === "group" &&
        v.includes(" : ") &&
        view(parts[i - 1]).includes(" : ")
      )
        return "\n" + v;
      return (
        (i &&
        v !== "," &&
        v !== ";" &&
        !v.startsWith(".") &&
        !v.startsWith("\n")
          ? " "
          : "") + v
      );
    })
    .join("");
}

// Only reduce a known constructor with the expected number and shape of
// arguments. An open list, a variable scalar or a different function stays
// visible. Named, non-literal computations are kept, even when called s1.
function application(parts) {
  if (parts.length === 1) return parts[0];
  const [first, a, b] = parts;
  const head = first;
  if (parts.length === 2 && head === "Char-of_nat" && typeof a === "string") {
    const c = character(a);
    if (c) return c;
  }
  if (
    parts.length === 2 &&
    head === "String-of_list" &&
    (a === nil || a?.kind === "chars")
  ) {
    return { kind: "word", value: a.value ?? "" };
  }
  if (
    parts.length === 3 &&
    (head === "List-cons-con" || head === "List-cons")
  ) {
    const merged = chain(a, b);
    if (merged) return merged;
    if (b === nil || b?.kind === "list")
      return { kind: "list", value: [view(a), ...(b.value ?? [])] };
    if (b?.kind === "words")
      return { kind: "list", value: [view(a), ...b.value.map(quote)] };
  }
  if (parts.length === 3 && (bin.has(head) || forms.has(head))) {
    return {
      kind: "infix",
      text: view(a) + " " + (bin.get(head) ?? forms.get(head)) + " " + view(b),
    };
  }
  if (head === "Eqᵖ" && parts.length === 4) {
    return { kind: "infix", text: view(parts[2]) + " ≡ᵖ " + view(parts[3]) };
  }
  if (parts.length === 3 && (head === "List-cons-con" || head === "List-cons"))
    return { kind: "infix", text: view(a) + " ∷ " + view(b) };
  if (parts.length === 2 && head === "Option-some-con")
    return { kind: "expr", text: "some " + view(a) };
  if (parts.length === 2 && head === "String-length")
    return { kind: "expr", text: "length " + view(a) };
  if (
    parts.length === 2 &&
    head === "List" &&
    (a === "String" || a === "Char")
  ) {
    return { kind: "listType", text: "List " + a };
  }
  if ((head === "List-take" || head === "List-drop") && parts.length === 3)
    return {
      kind: "expr",
      text: head.slice(5) + " " + view(a) + " " + view(b),
    };
  return { kind: "expr", text: spaced(parts) };
}

function argument(x) {
  if (x === nil || ["word", "words", "chars", "char", "list"].includes(x?.kind))
    return x;
  return { kind: "group", text: "(" + view(x) + ")", inner: x };
}

function resolve(seq, parent, depth = 0) {
  if (depth > 840) throw Error("Overlong nested term");
  const locals = Object.create(parent);
  let current = [],
    out = [],
    declarations = [];
  function flush() {
    if (current.length) {
      const result = application(current);
      // The final operand of × is often an unparenthesized prefix equality.
      // Once written infix, group it so it still denotes a product of proofs.
      out.push(
        out.at(-1) === "×" && result?.kind === "infix"
          ? argument(result)
          : result,
      );
      current = [];
    }
  }
  function finish() {
    flush();
    const value =
      out.length === 1 ? out[0] : { kind: "expr", text: spaced(out) };
    if (!declarations.length) return value;
    return { kind: "expr", text: declarations.join("\n") + "\n" + view(value) };
  }
  for (let pos = 0; pos < seq.length; pos++) {
    const t = seq[pos];
    // A lambda introduces fresh locals in the rest of this group. Its body
    // is its own application, so "λ x. List-cons-con x ..." still reads as a list.
    if (t === "λ") {
      let stop = pos + 1;
      while (
        stop < seq.length &&
        typeof seq[stop] === "string" &&
        !seq[stop].endsWith(".")
      )
        stop++;
      if (
        stop < seq.length &&
        typeof seq[stop] === "string" &&
        seq[stop].endsWith(".")
      ) {
        const params = seq.slice(pos + 1, stop + 1);
        for (const param of params) {
          const bound = param.replace(/\.$/, "");
          locals[bound] = bound;
        }
        flush();
        out.push("λ " + params.join(" "));
        pos = stop;
        continue;
      }
    }
    if (t === "let" && typeof seq[pos + 1] === "string") {
      let eq = pos + 2,
        end = eq,
        level = 0;
      while (eq < seq.length && seq[eq] !== "=") eq++;
      for (end = eq + 1; end < seq.length; end++) {
        if (seq[end] === "let") level++;
        if (seq[end] === "in" && level-- === 0) break;
      }
      if (end === seq.length || eq >= seq.length) {
        current.push(t);
        continue;
      }
      const name = seq[pos + 1];
      const rhs = resolve(seq.slice(eq + 1, end), locals, depth + 1);
      const alias =
        /^s\d+$/.test(name) &&
        (["word", "char", "chars", "listType"].includes(rhs?.kind) ||
          (rhs?.kind === "words" && rhs.value.length <= 12) ||
          ["List-cons", "List-take", "List-drop"].includes(rhs) ||
          bin.has(rhs) ||
          forms.has(rhs));
      if (alias) locals[name] = rhs;
      else {
        const lhs =
          name +
          (pos + 2 < eq
            ? " " + view(resolve(seq.slice(pos + 2, eq), locals, depth + 1))
            : "");
        if (current.length || out.length) {
          declarations.push(view(finish()));
          current = [];
          out = [];
          declarations = [declarations.at(-1)];
        }
        declarations.push("let " + lhs + " = " + view(rhs) + " in");
        locals[name] = name;
      }
      pos = end;
      continue;
    }
    if (typeof t === "object") {
      // Here braces mean explicit bridge arguments. Keep a declaration's
      // {x : A} binders, dependent arguments and record fields visible.
      if (t.left === "(") {
        current.push(argument(resolve(t.nodes, locals, depth + 1)));
        continue;
      }
      if (t.left === "⦃" && t.nodes[1] === "=") continue;
      if (
        t.left === "{" &&
        current.at(-1) !== "record" &&
        (t.nodes.every((v) => typeof v === "string" && /^(?:\d+|,)$/.test(v)) ||
          (t.nodes[1] === "=" &&
            ["α", "β", "γ", "A", "B", "a", "b", "c", "u", "v"].includes(
              t.nodes[0],
            ) &&
            current.length === 1 &&
            (bin.has(current[0]) || /^(?:List|Nat)-/.test(current[0]))))
      )
        continue;
      current.push(
        t.left +
          view(resolve(t.nodes, locals, depth + 1)) +
          brackets.get(t.left),
      );
      continue;
    }
    if (["→", "×", ":", "=", ";", "|", "↦", ",", "unfolding"].includes(t)) {
      flush();
      out.push(t);
      continue;
    }
    if (typeof t === "string" && /^s\d+$/.test(t) && seq[pos + 1] === ":") {
      locals[t] = t;
    }
    if (t.startsWith(".") && t.length > 1 && current.length) {
      const base = current.pop();
      let name = view(base);
      if (base?.kind === "group" && typeof base.inner === "string")
        name = base.inner;
      current.push({ kind: "projection", text: name + t });
      continue;
    }
    if (t === "List-nil-con") current.push(nil);
    else if (t in locals) current.push(locals[t]);
    else current.push(t);
  }
  return finish();
}

// Wrap between clauses, never inside names, quotations or escape sequences.
function layout(text, width) {
  const lines = [];
  for (const line of text.split("\n")) {
    if (line.length <= width) {
      lines.push(line);
      continue;
    }
    let row = "",
      depth = 0,
      start = 0;
    const cuts = [];
    for (const m of line.matchAll(
      /"(?:[^"\\\n]|\\.)*"|[()[\]]| (?:×|→|↔|≡|∧ᵖ|∨ᵖ) |, /gu,
    )) {
      if (m[0][0] === '"') continue;
      if (m[0] === "(" || m[0] === "[") depth++;
      else if (m[0] === ")" || m[0] === "]") depth--;
      else
        cuts.push({
          index: m.index + m[0].length,
          depth,
          operator: m[0].trim(),
        });
    }
    let next = 0;
    while (line.length - start > width) {
      while (next < cuts.length && cuts[next].index < start + 10) next++;
      let cut = cuts[next];
      for (
        let i = next + 1;
        i < cuts.length && cuts[i].index <= start + width + 5;
        i++
      ) {
        if (cuts[i].depth <= cut.depth) cut = cuts[i];
      }
      if (!cut || cut.index >= line.length) break;
      lines.push(row + line.slice(start, cut.index).trimEnd());
      start = cut.index;
      row = "  ".repeat(Math.min(3, Math.max(1, cut.depth)));
    }
    lines.push(row + line.slice(start));
  }
  return lines.join("\n");
}

// A quotation proof carries evidence that the linked Talmud lemmas hold.
// In the short view name the lemmas as Lean does. Match the complete
// right-associated product, keep the actual AnTT operands and refuse a
// different shape. The full expansions and checked source remain available.
function quotation(name, signature, links) {
  if (!links?.length || links.some((n) => !/^Talmud\.[\w.']+$/.test(n))) return;
  const seq = parseTerms(signature);
  const at = seq.lastIndexOf("◌↔◌"),
    product = seq.at(-1)?.nodes;
  if (
    at < 0 ||
    seq[at + 2]?.left !== "(" ||
    at + 4 !== seq.length ||
    !product ||
    product[0]?.left !== "(" ||
    product[1] !== "×"
  )
    return;
  let rest = product.slice(2);
  let extra;
  // Some quotations also check a written-out divine name against an
  // abbreviation. This is an independent condition, not witness material.
  if (rest.length === 1 && rest[0]?.left === "(") {
    const pair = rest[0].nodes;
    if (pair[0]?.nodes?.[0] === "AfterAbbreviation" && pair[1] === "×") {
      extra = pair[0];
      rest = pair.slice(2);
    }
  }
  for (let i = 0; i < links.length; i++) {
    if (rest.length === 1 && rest[0]?.left === "(") rest = rest[0].nodes;
    let pair = rest;
    if (i + 1 < links.length) {
      if (rest[0]?.left !== "(" || rest[1] !== "×") return;
      pair = rest[0].nodes;
      rest = rest.slice(2);
    }
    if (
      pair[0] !== "Holds" ||
      pair[1]?.left !== "{" ||
      pair[1].nodes[0] !== "P" ||
      pair[1].nodes[1] !== "=" ||
      pair.length < 3
    )
      return;
  }
  // Only aliases still used by either side of the quotation are needed here.
  const abbreviated = [
    ...seq.slice(0, -1),
    extra ? { left: "(", nodes: [product[0], "×", extra] } : product[0],
  ];
  const prefix = seq.indexOf("→") + 1;
  if (!prefix || prefix > at) return;
  const locals = [];
  for (let i = prefix; i < at;) {
    if (seq[i] !== "let" || !/^s[0-9]+$/.test(seq[i + 1])) return;
    let end = i + 2,
      nested = 0;
    for (; end < at; end++) {
      if (seq[end] === "let") nested++;
      if (seq[end] === "in" && nested-- === 0) break;
    }
    if (end === at) return;
    locals.push(seq.slice(i, end + 1));
    i = end + 1;
  }
  const used = new Set();
  function visit(nodes) {
    for (const n of nodes) {
      if (typeof n === "string") {
        if (/^s\d+$/.test(n)) used.add(n);
      } else visit(n.nodes);
    }
  }
  visit(abbreviated.slice(at));
  const dependencies = [];
  for (const row of locals.reverse()) {
    if (!used.has(row[1])) continue;
    dependencies.unshift(row);
    visit(row.slice(2));
  }
  const reduced = [
    ...seq.slice(0, prefix),
    ...dependencies.flat(),
    ...abbreviated.slice(at),
  ];
  const lines = view(resolve(reduced, null)).split("\n");
  let claim = lines.pop();
  if (!claim.includes(" ↔ ")) return;
  let required = new Set(claim.match(/\bs[0-9]+\b/g) ?? []);
  const kept = [];
  for (let i = lines.length - 1; i >= 0; i--) {
    const binding = /^let (s\d+) /.exec(lines[i]);
    if (binding && !required.has(binding[1])) continue;
    if (!binding && !lines[i].endsWith("→")) return;
    const local =
      /^let (s\d+) : List String = ((?:take|drop) \d+ [^"]+) in$/.exec(
        lines[i],
      );
    if (local && !kept.length) {
      for (const k of local[2].match(/\bs[0-9]+\b/g) ?? []) required.add(k);
      claim = claim.replace(
        new RegExp("\\b" + local[1] + "\\b", "g"),
        () => "(" + local[2] + ")",
      );
      continue;
    }
    kept.unshift(lines[i]);
    for (const k of lines[i].match(/\bs[0-9]+\b/g) ?? []) required.add(k);
  }
  return (
    name +
    " :\n  " +
    [
      ...kept,
      claim
        .replace(" ↔ ", " ↔\n    ")
        .replace(" × (AfterAbbreviation ", "\n    × (AfterAbbreviation "),
      ...links.map((n) => "  × Holds " + n),
    ].join("\n  ")
  );
}

function readClause(s) {
  return view(resolve(parseTerms(s), null));
}

export function reading(code, equationOffset, module = "", lemmas) {
  // Shorten only the current module's own generated prefix. The linked
  // source retains all qualified names.
  const prefix = /^VerifiedTalmud\/\w+$/.test(module)
    ? "Talmud-" + module.split("/").at(-1) + "-"
    : /^(Bible|Quotations)\/?\w*$/.test(module)
      ? module.replace("/", "-") + "-"
      : "";
  const tokens = /"(?:[^"\\\n]|\\.)*"|[^\s(){}⦃⦄;,"]+/gu;
  let pretty = code;
  if (prefix && code.includes(prefix)) {
    const originals = new Set(code.match(tokens));
    pretty = code.replace(tokens, (s) => {
      const short = s.slice(prefix.length);
      return s.startsWith(prefix) &&
        short &&
        !originals.has(short) &&
        !/^(?:s\d+|let|in|record|unfolding|pub|abbrev)$/.test(short)
        ? short
        : s;
    });
  }
  const lines = pretty.split("\n");
  if (
    !Number.isInteger(equationOffset) ||
    equationOffset <= 0 ||
    equationOffset >= lines.length
  )
    return null;
  const signature = lines.slice(0, equationOffset).join("\n");
  const body = lines.slice(equationOffset).join("\n");
  const head = /^((?:abbrev )?pub \S+)\s*:\s*/.exec(signature);
  const equal = body.search(/ =(?=\s)/u);
  if (!head || equal === -1 || code.includes("{-") || /(^|\s)--/.test(code))
    return null;
  try {
    const raw = signature.slice(head[0].length);
    const claim = readClause(raw);
    const term = readClause(body.slice(equal + 2));
    if (!term || !claim) return null;
    return {
      name: head[1],
      summary: lemmas ? quotation(head[1], raw, lemmas) : undefined,
      claim,
      statement:
        head[1] + " :\n  " + layout(claim, 45).split("\n").join("\n  "),
      proof:
        body.slice(0, equal).trim() +
        " =\n  " +
        layout(term, 72).split("\n").join("\n  "),
    };
  } catch {
    // Older or hand-written files always retain the checked source.
    return null;
  }
}

export function proofNotation(p) {
  const module =
    p.file?.replace(/^AnTT\/sources\/src\//, "").replace(/\.antt$/, "") ?? "";
  return reading(p.code, p.equation - p.line, module, p.lemmas);
}

export function fragments(text) {
  const nodes = [];
  let start = 0;
  const pattern =
    /"(?:[^"\\\n]|\\.)*"|(?:^|(?<=[\s(]))(?:pub|let|in|record|abbrev|unfolding|elim|where)(?=\s)|[≡→↦×↔≤≥∧∨∷·λ]/gu;
  for (const m of text.matchAll(pattern)) {
    const token = m[0];
    if (text.length > 12000 && !token.startsWith('"')) continue;
    if (m.index > start) nodes.push({ text: text.slice(start, m.index) });
    if (token.startsWith('"')) {
      nodes.push({
        text: token.slice(1, -1),
        kind: "quoted",
        rtl: /[\u0590-\u05ff]/u.test(token),
      });
    } else
      nodes.push({
        text: token,
        kind: token.length === 1 ? "operator" : "keyword",
      });
    start = m.index + token.length;
  }
  if (start < text.length) nodes.push({ text: text.slice(start) });
  return nodes;
}
