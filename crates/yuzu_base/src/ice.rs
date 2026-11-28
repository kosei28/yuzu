//! Internal Compiler Error (ICE) reporting macro.
//!
//! Use [`ice!`] strictly for unreachable compiler invariants — never for user input errors.

/// Abort compilation with a clearly formatted Internal Compiler Error message.
#[macro_export]
macro_rules! ice {
    ($($arg:tt)*) => {{
        ::core::panic!(
            "Internal Compiler Error (ICE) in Yuzu compiler: {}\n\
             This is a bug in the compiler, not in your Yuzu code. Please report it.",
            ::core::format_args!($($arg)*)
        )
    }};
}
