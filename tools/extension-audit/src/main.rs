//! Reproduce the observations in EXTENSION_AUDIT.md without changing the engine.
#![forbid(unsafe_code)]
mod casts;
mod costs;
mod host;
mod mixer;
mod rotation;
mod rules;
type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result {
    if std::env::args().any(|a| a == "--products") {
        costs::products()?;
        return rules::products();
    }
    casts::run()?;
    host::run()?;
    mixer::run()?;
    costs::run()?;
    rules::run()?;
    rotation::run()
}
