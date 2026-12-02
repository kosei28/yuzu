// Minimal RFC 8259 JSON runtime bridge for Yuzu `std:json` (zero external dependencies).
import { $yuzuThrow } from "./runtime.mjs";

function $fromJsJson(v) {
  if (v === null) return { type: "Null" };
  if (typeof v === "boolean") return { type: "Bool", value: v };
  if (typeof v === "number") return { type: "Num", value: v };
  if (typeof v === "string") return { type: "Str", value: v };
  if (Array.isArray(v)) return { type: "Arr", value: v.map($fromJsJson) };
  if (typeof v === "object") {
    const map = new Map();
    for (const [k, val] of Object.entries(v)) {
      map.set(k, $fromJsJson(val));
    }
    return { type: "Obj", value: map };
  }
  return { type: "Null" };
}

function $toJsJson(v) {
  if (!v || typeof v !== "object") return null;
  switch (v.type) {
    case "Null":
      return null;
    case "Bool":
    case "Num":
    case "Str":
      return v.value;
    case "Arr":
      return v.value.map($toJsJson);
    case "Obj": {
      const out = Object.create(null);
      for (const [k, val] of v.value.entries()) {
        out[k] = $toJsJson(val);
      }
      return out;
    }
    default:
      return null;
  }
}

// Public `std:json` API helpers.

export function $yuzu_Json_getStr(val, key) {
  if (val && val.type === "Obj" && val.value instanceof Map) {
    const entry = val.value.get(key);
    if (entry && entry.type === "Str") {
      return { type: "Some", value: entry.value };
    }
  }
  return { type: "None" };
}

// Compiler-internal helpers used by specialized `Json::decode<T>` / `Json::encode<T>` codegen.

export function $yuzu_Json_parseRaw(raw) {
  try {
    return $fromJsJson(JSON.parse(raw));
  } catch (_e) {
    throw $yuzuThrow({ type: "InvalidJson" });
  }
}

export function $yuzu_Json_stringifyRaw(val) {
  return JSON.stringify($toJsJson(val));
}

export function $yuzu_Json_isSafeInt(n) {
  return typeof n === "number" && Number.isSafeInteger(n);
}

export function $yuzu_Json_dictEntries(map) {
  return Array.from(map.entries());
}

export function $yuzu_Json_arrPush(arr, val) {
  arr.push(val);
  return undefined;
}

export function $yuzu_Json_dictPut(map, key, val) {
  map.set(key, val);
  return undefined;
}
