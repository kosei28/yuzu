//! End-to-end tests compiling `.yuzu` -> `.mjs` and executing on real Node.js ESM.

mod codegen_and_runtime;
mod common;
mod comptime_and_json;
mod core;
mod effects_and_async;
mod extern_ffi;
mod multifile_and_projects;
mod types_and_rows;
