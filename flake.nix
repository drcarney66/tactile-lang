{
  description = "Tactile: a self-hosting, kernel-checked systems language";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # lean4lean (draft PR 54), whose theory kernel/spec mirrors, and its one Lake dependency.
  inputs.lean4lean-src = {
    url = "github:digama0/lean4lean/9d319dc6c08715322d379a1990291d04e59d4b5a";
    flake = false;
  };
  inputs.batteries-src = {
    url = "github:leanprover-community/batteries/66e469188fe07963e5cf666c7d4433f45b8131c5";
    flake = false;
  };

  # Development shell with exactly the tools tools/bootstrap.sh uses: clang and nm (stdenv, plus
  # clang on Linux), llvm-objdump (LLVM), lean and leanc, and nanoda_bin (an independent Lean 4
  # kernel). python3 runs the fuzzer in tools/fuzz, and perf (Linux) profiles tlc. TL_LEAN4LEAN is
  # lean4lean's built theory, against which tools/mirror checks kernel/spec.
  outputs =
    {
      self,
      nixpkgs,
      lean4lean-src,
      batteries-src,
    }:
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
          nanodaSrc = pkgs.fetchFromGitHub {
            owner = "ammkrn";
            repo = "nanoda_lib";
            rev = "8de7e0c4ed3052745a7f8725164efd9e76d84c56";
            hash = "sha256-Wr4oXQHuTA7euSkhfbej+1zV8ERI6xJmkkCrzJvpRNc=";
          };
          nanoda = pkgs.rustPlatform.buildRustPackage {
            pname = "nanoda";
            version = "0.4.31-unstable-2026-10-29";
            src = nanodaSrc;
            # Upstream accepts a proof of False through an ill typed recursor rule; the gate tests
            # `fixture.nanoda.rec_rule_ill_typed_false*` fail without this patch.
            patches = [ ./tools/nanoda-patches/check-rec-rules.patch ];
            # Crates are fetched one by one from the lockfile with `fetchurl`, which relies on the
            # pinned checksums rather than the sandbox CA bundle, so TLS-intercepting proxies work.
            cargoLock.lockFile = "${nanodaSrc}/Cargo.lock";
            doCheck = false;
            meta = {
              description = "Independent type checker for Lean 4 exports";
              homepage = "https://github.com/ammkrn/nanoda_lib";
              license = lib.licenses.asl20;
              mainProgram = "nanoda_bin";
            };
          };
          lean4lean = pkgs.stdenv.mkDerivation {
            pname = "lean4lean-theory";
            version = lean4lean-src.shortRev;
            src = lean4lean-src;
            patches = [ ./tools/mirror/lean4lean-lean-4.35.patch ];
            # Batteries becomes a directory of the build, so Lake needs no network and no manifest.
            postPatch = ''
              cp -r ${batteries-src} batteries
              chmod -R u+w batteries
              rm lake-manifest.json
              substituteInPlace lakefile.toml \
                --replace-fail 'git = "https://github.com/leanprover-community/batteries"' 'path = "batteries"' \
                --replace-fail 'rev = "v4.35.0"' ""
            '';
            nativeBuildInputs = [ lean ];
            buildPhase = ''
              runHook preBuild
              # The declarative theory, not its metatheory (10 minutes more), and Verify/Typing/Expr for
              # its literals and reflection predicates; extend as tools/mirror does.
              HOME=$TMPDIR LEAN_NUM_THREADS=$NIX_BUILD_CORES lake build \
                Lean4Lean.Theory.VExpr.Telescope Lean4Lean.Theory.Typing.Env Lean4Lean.Verify.Typing.Expr
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p $out/lib/lean
              cp -r .lake/build/lib/lean/. batteries/.lake/build/lib/lean/. $out/lib/lean/
              runHook postInstall
            '';
          };
        in
        assert lib.assertMsg (
          lib.trim (builtins.readFile ./lean-toolchain) == "leanprover/lean4:v${leanVersion}"
        ) "lean-toolchain does not name Lean ${leanVersion}";
        {
          packages.nanoda = nanoda;
          packages.lean4lean = lean4lean;
          devShells.default = pkgs.mkShell {
            packages = [
              lean
              nanoda
              pkgs.llvmPackages.llvm
              pkgs.python3
            ]
            # The darwin stdenv already provides clang; the Linux one is GCC.
            ++ lib.optionals pkgs.stdenv.hostPlatform.isLinux [
              pkgs.clang
              pkgs.perf
            ];
            TL_LEAN4LEAN = "${lean4lean}/lib/lean";
          };
        };
      all = nixpkgs.lib.genAttrs systems perSystem;
    in
    {
      packages = nixpkgs.lib.mapAttrs (_: s: s.packages) all;
      devShells = nixpkgs.lib.mapAttrs (_: s: s.devShells) all;
    };
}
