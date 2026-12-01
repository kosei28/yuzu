// Yuzu std:async runtime implementations.
import { $yuzuBox, $yuzuPromise, $yuzuTask, $yuzuUnbox } from "./runtime.mjs";

export function $yuzu_Async_all(tasks) {
  return $yuzuTask(
    Promise.all(tasks.map($yuzuPromise)).then((boxes) => $yuzuBox(boxes.map($yuzuUnbox))),
  );
}
