{
  description = "Hybrid Shen + Rosette/Z3 + egglog WebAssembly Superoptimizer";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "x86_64-linux" "aarch64-linux" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: {
        default = pkgs.mkShell {
          packages = with pkgs; [
            rustc
            cargo
            wasm-tools
            wasmtime
            racket
            z3
          ];
          shellHook = ''
            export RACKET_BIN="${pkgs.racket}/bin/racket"
          '';
        };
      });
    };
}
