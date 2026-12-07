{
  description = "Hybrid Shen (shen-jit) + Rosette/Z3 + LLM CEGIS + egglog WebAssembly Superoptimizer";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    shen-jit = {
      url = "github:tizoc/shen-jit";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, shen-jit }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "x86_64-linux" "aarch64-linux" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      packages = forAll (pkgs: {
        shen-jit-src = shen-jit;
      });

      devShells = forAll (pkgs: {
        default = pkgs.mkShell {
          packages = with pkgs; [
            rustc
            cargo
            wasm-tools
            wasmtime
            racket
            z3
            nodejs_22
            gnumake
            clang
          ];
          shellHook = ''
            export RACKET_BIN="${pkgs.racket}/bin/racket"
            export SHEN_JIT_SRC="${shen-jit}"
            if [ -x "../shen-jit/build/shen-jit" ]; then
              export SHEN_JIT_BIN="$(cd ../shen-jit && pwd)/build/shen-jit"
            elif [ -x "../shen-jit/build/runtime" ]; then
              export SHEN_JIT_BIN="$(cd ../shen-jit && pwd)/build/runtime"
            fi
            echo "wasm-superopt dev shell ready:"
            echo "  Rust:     $(rustc --version)"
            echo "  Racket:   $(racket --version | awk '{print $4}')"
            echo "  Z3:       $(z3 --version | awk '{print $3}')"
            echo "  Node:     $(node -v)"
            echo "  shen-jit: ''${SHEN_JIT_BIN:-$SHEN_JIT_SRC (run scripts/build-shen-jit.sh)}"
          '';
        };
      });
    };
}
