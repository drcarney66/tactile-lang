{
  description = "Tactile: a self-hosting, kernel-checked systems language";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  # Development shell with exactly the tools tools/bootstrap.sh uses: clang and nm (stdenv),
  # llvm-objdump (LLVM), lean and leanc, and nanoda_bin (an independent Lean 4 kernel).
  outputs =
    { self, nixpkgs }:
    let
      leanVersion = "4.35.0";
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      perSystem =
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          lib = pkgs.lib;
          lean =
            if pkgs.lean4.version == leanVersion then
              pkgs.lean4
            else
              throw "lean pin drifted: flake.nix wants ${leanVersion}, nixpkgs provides ${pkgs.lean4.version}";
          nanoda = pkgs.rustPlatform.buildRustPackage {
            pname = "nanoda";
            version = "0.4.31-unstable-2026-10-29";
            src = pkgs.fetchFromGitHub {
              owner = "ammkrn";
              repo = "nanoda_lib";
              rev = "8de7e0c4ed3052745a7f8725164efd9e76d84c56";
              hash = "sha256-Wr4oXQHuTA7euSkhfbej+1zV8ERI6xJmkkCrzJvpRNc=";
            };
            cargoHash = "sha256-/rz4fb/ns/PDl4y218fZubXcmf7bijlCFZIAnhqdoTY=";
            doCheck = false;
            meta = {
              description = "Independent type checker for Lean 4 exports";
              homepage = "https://github.com/ammkrn/nanoda_lib";
              license = lib.licenses.asl20;
              mainProgram = "nanoda_bin";
            };
          };
        in
        assert lib.assertMsg (
          lib.trim (builtins.readFile ./lean-toolchain) == "leanprover/lean4:v${leanVersion}"
        ) "lean-toolchain does not name Lean ${leanVersion}";
        {
          packages.nanoda = nanoda;
          devShells.default = pkgs.mkShell {
            packages = [
              lean
              nanoda
              pkgs.llvmPackages.llvm
            ];
          };
        };
      all = nixpkgs.lib.genAttrs systems perSystem;
    in
    {
      packages = nixpkgs.lib.mapAttrs (_: s: s.packages) all;
      devShells = nixpkgs.lib.mapAttrs (_: s: s.devShells) all;
    };
}
