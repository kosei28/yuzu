// Yuzu std:async runtime implementations.

export function $yuzu_Async_all(tasks) {
  const p = Promise.all(tasks);
  p.catch(() => {});
  return p;
}
