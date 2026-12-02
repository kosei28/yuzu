// Minimal Yuzu ESM runtime helpers (zero external dependencies).

const $YUZU_BOX = Symbol("yuzuBox");
const $YUZU_TASK = Symbol("yuzuTask");

export function $yuzuIntDiv(a, b) {
  if (b === 0) return 0;
  const q = Math.trunc(a / b);
  return q === 0 ? 0 : q;
}

export function $yuzuBox(v) {
  return { [$YUZU_BOX]: true, v };
}

export function $yuzuTask(promise) {
  promise.catch(() => {});
  return { [$YUZU_TASK]: true, p: promise };
}

export function $yuzuFromPromise(raw, onReject, onResolve) {
  const p = Promise.resolve(raw);
  const box = onResolve ? (v) => $yuzuBox(onResolve(v)) : $yuzuBox;
  return $yuzuTask(onReject ? p.then(box, onReject) : p.then(box));
}

export function $yuzuToPromise(x, mapOk) {
  const p = Promise.resolve($yuzuPromise(x)).then($yuzuUnbox);
  return mapOk ? p.then(mapOk) : p;
}

export function $yuzuPromise(x) {
  return x && x[$YUZU_TASK] === true ? x.p : x;
}

export function $yuzuUnbox(res) {
  return res && res[$YUZU_BOX] === true ? res.v : res;
}

export function $yuzuSpawn(promise) {
  if (promise && promise[$YUZU_TASK] === true) return promise;
  if (promise && typeof promise.catch === "function") {
    promise.catch(() => {});
  }
  return promise;
}

export function $yuzuThrow(variant) {
  return Object.defineProperty({ ...variant }, "$yuzuThrow", {
    value: true,
    enumerable: false,
  });
}

export function $yuzuDefine(obj, key, val) {
  Object.defineProperty(obj, key, {
    value: val,
    enumerable: true,
    configurable: true,
    writable: true,
  });
}

export function $yuzuEq(a, b) {
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") {
    return a === b;
  }
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (!$yuzuEq(a[i], b[i])) return false;
    }
    return true;
  }
  if (a instanceof Map || b instanceof Map) {
    if (!(a instanceof Map) || !(b instanceof Map) || a.size !== b.size) return false;
    for (const [k, v] of a.entries()) {
      // IEEE 754 `NaN !== NaN`: Map.prototype.has uses SameValueZero, so reject NaN keys.
      if (k !== k || !b.has(k) || !$yuzuEq(v, b.get(k))) return false;
    }
    return true;
  }
  const keysA = Object.keys(a);
  const keysB = Object.keys(b);
  if (keysA.length !== keysB.length) return false;
  for (const k of keysA) {
    if (!Object.prototype.hasOwnProperty.call(b, k)) return false;
    if (!$yuzuEq(a[k], b[k])) return false;
  }
  return true;
}
