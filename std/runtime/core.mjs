// Yuzu std:prelude core value module implementations.

export function $yuzu_Int_div(a, b) {
  if (b === 0) return { type: "None" };
  const q = Math.trunc(a / b);
  return { type: "Some", value: q === 0 ? 0 : q };
}

export function $yuzu_Int_rem(a, b) {
  if (b === 0) return { type: "None" };
  const r = a % b;
  return { type: "Some", value: r === 0 ? 0 : r };
}

export function $yuzu_String_len(s) {
  return s.length;
}

export function $yuzu_String_contains(haystack, needle) {
  return haystack.includes(needle);
}

export function $yuzu_Array_get(xs, index) {
  if (!Number.isSafeInteger(index) || index < 0 || index >= xs.length) return { type: "None" };
  return { type: "Some", value: xs[index] };
}

export function $yuzu_Array_len(xs) {
  return xs.length;
}

export function $yuzu_Dict_empty() {
  return new Map();
}

export function $yuzu_Dict_get(dict, key) {
  if (!dict.has(key)) return { type: "None" };
  return { type: "Some", value: dict.get(key) };
}

export function $yuzu_Dict_set(dict, key, value) {
  const next = new Map(dict);
  next.set(key, value);
  return next;
}
