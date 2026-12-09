pub mod aegraph;
pub mod learn;
pub mod module;
pub mod wasmgc;
pub mod window;

pub const DEFAULT_RULES_SEXPR: &str = include_str!("../../rules/generic.sexpr");

/// Optimize a WebAssembly module using the bundled Z3-certified generic rules
/// plus any optional extra rules in S-expression format.
pub fn optimize_bytes(
    bytes: &[u8],
    extra_rules: Option<&str>,
) -> Result<(Vec<u8>, window::Stats, usize), String> {
    let mut rules = window::parse_rules(DEFAULT_RULES_SEXPR)?;
    if let Some(extra) = extra_rules {
        if !extra.trim().is_empty() {
            rules.extend(window::parse_rules(extra)?);
        }
    }
    let rules_count = rules.len();
    let (out, stats) = module::optimize_module(bytes, &rules)?;
    Ok((out, stats, rules_count))
}

#[cfg(feature = "wasm")]
mod wasm_api {
    use super::*;
    use wasm_bindgen::prelude::*;

    #[wasm_bindgen]
    pub struct OptimizeResult {
        wasm: Vec<u8>,
        rules_count: usize,
        functions: usize,
        functions_changed: usize,
        windows: usize,
        windows_rewritten: usize,
        windows_rejected: usize,
        loops_collapsed: usize,
        branches_folded: usize,
        bytes_before: usize,
        bytes_after: usize,
        module_bytes_before: usize,
        module_bytes_after: usize,
    }

    #[wasm_bindgen]
    impl OptimizeResult {
        #[wasm_bindgen(getter)]
        pub fn wasm(&self) -> Vec<u8> {
            self.wasm.clone()
        }
        #[wasm_bindgen(getter)]
        pub fn rules_count(&self) -> usize {
            self.rules_count
        }
        #[wasm_bindgen(getter)]
        pub fn functions(&self) -> usize {
            self.functions
        }
        #[wasm_bindgen(getter)]
        pub fn functions_changed(&self) -> usize {
            self.functions_changed
        }
        #[wasm_bindgen(getter)]
        pub fn windows(&self) -> usize {
            self.windows
        }
        #[wasm_bindgen(getter)]
        pub fn windows_rewritten(&self) -> usize {
            self.windows_rewritten
        }
        #[wasm_bindgen(getter)]
        pub fn windows_rejected(&self) -> usize {
            self.windows_rejected
        }
        #[wasm_bindgen(getter)]
        pub fn loops_collapsed(&self) -> usize {
            self.loops_collapsed
        }
        #[wasm_bindgen(getter)]
        pub fn branches_folded(&self) -> usize {
            self.branches_folded
        }
        #[wasm_bindgen(getter)]
        pub fn bytes_before(&self) -> usize {
            self.bytes_before
        }
        #[wasm_bindgen(getter)]
        pub fn bytes_after(&self) -> usize {
            self.bytes_after
        }
        #[wasm_bindgen(getter)]
        pub fn module_bytes_before(&self) -> usize {
            self.module_bytes_before
        }
        #[wasm_bindgen(getter)]
        pub fn module_bytes_after(&self) -> usize {
            self.module_bytes_after
        }
    }

    #[wasm_bindgen]
    pub fn default_rules_count() -> usize {
        window::parse_rules(DEFAULT_RULES_SEXPR)
            .map(|r| r.len())
            .unwrap_or(0)
    }

    #[wasm_bindgen]
    pub fn optimize_wasm_bytes(bytes: &[u8]) -> Result<OptimizeResult, JsValue> {
        optimize_wasm_with_rules(bytes, "")
    }

    #[wasm_bindgen]
    pub fn optimize_wasm_with_rules(
        bytes: &[u8],
        extra_rules: &str,
    ) -> Result<OptimizeResult, JsValue> {
        let extra = if extra_rules.trim().is_empty() {
            None
        } else {
            Some(extra_rules)
        };
        let (out, stats, rules_count) =
            optimize_bytes(bytes, extra).map_err(|e| JsValue::from_str(&e))?;
        Ok(OptimizeResult {
            module_bytes_before: bytes.len(),
            module_bytes_after: out.len(),
            wasm: out,
            rules_count,
            functions: stats.functions,
            functions_changed: stats.functions_changed,
            windows: stats.windows,
            windows_rewritten: stats.windows_rewritten,
            windows_rejected: stats.windows_rejected,
            loops_collapsed: stats.loops_collapsed,
            branches_folded: stats.branches_folded,
            bytes_before: stats.bytes_before,
            bytes_after: stats.bytes_after,
        })
    }
}
