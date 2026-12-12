# Development shell for vo-checker.
#
# `nix-shell` picks this file over default.nix.  It gives the dependencies of
# vo-checker in the default bundle of the coq-nix-toolbox (see default.nix and
# .nix/config.nix): Rocq 9.1, Stdlib, Equations, ExtLib and the MetaRocq
# packages up to the safe checker (see .nix/coq-overlays/metarocq), built with
# OCaml 5 (with flambda and frame pointers) rather than the OCaml 4.14 that
# nixpkgs uses for Rocq 9.1, as in CertiRocq's shell.nix.  It also has what is
# needed to work on vo-checker from VS Code and with agents:
#
#  - pyrocq (`pyrocq-server`), the Rocq document manager used by rocq-mcp
#    (>= 0.4.0), which needs OCaml >= 5.3;
#  - the VsRocq language server (`vsrocqtop`) of nixpkgs, for Rocq 9.1;
#  - the OCaml language server (`ocamllsp`), for src/.
#
# The same toolbox and overlays as CertiRocq's shell give the same derivations,
# so what that shell has built (OCaml, Rocq, the libraries, pyrocq) is reused;
# MetaRocq is built again when its 9.1 branch has moved.
#
# `.nix/env-exec cmd args` runs a command in this environment, e.g. a Rocq
# MCP server (~/dev/rocq/rocq-mcp-launch does so in a checkout that has it).
#
# `nix-shell --arg ocaml5 false` gives instead the shell of the toolbox, with
# OCaml 4.14 as in CI, and `nix-shell --argstr job <job>` the environment of
# that CI job, e.g. `--argstr job metarocq-vo-checker`.
#
# Only nix-shell uses this file: CI (nix-build) still goes through default.nix.
args@{ ocaml5 ? true, ... }:
let
  toolboxArgs = builtins.removeAttrs args [ "ocaml5" ];

  # The packages of the toolbox for the bundle, with Rocq built with the
  # latest OCaml of nixpkgs.  nixpkgs hardcodes OCaml 4.14 for Rocq 9.0-9.1
  # in rocq-core and in the coq compatibility package, which selects its
  # OCaml on its own: both are overridden.  The libraries (coqPackages is an
  # alias of rocqPackages) are then built with that OCaml.
  setup = (import ./default.nix ({ inNixShell = false; }
    // builtins.removeAttrs toolboxArgs [ "job" ])).passthru.setup;
  bundle = toolboxArgs.bundle or setup.config.default-bundle;
  pkgs = setup.instances.${bundle}.pkgs.appendOverlays [
    (self: super:
      let
        ocamlPackages = self.ocaml-ng.ocamlPackages_latest.overrideScope
          (oself: osuper: {
            ocaml = osuper.ocaml.override {
              flambdaSupport = true;
              framePointerSupport = true;
            };
            # pyrocq needs memprof-limits, whose nixpkgs version (0.2.1)
            # does not support OCaml 5.
            memprof-limits = osuper.memprof-limits.overrideAttrs (o: {
              version = "0.3.0";
              src = self.fetchFromGitLab {
                owner = "gadmm";
                repo = "memprof-limits";
                tag = "v0.3.0";
                hash = "sha256-k/uB1jDQtE/PkVPU8zg8cpOmlPttTWVpKerQ0HuWfuI=";
              };
              nativeBuildInputs = (o.nativeBuildInputs or [ ])
                ++ [ oself.cppo ];
              meta = o.meta // { broken = false; };
            });
          });
      in {
        rocqPackages = super.rocqPackages.overrideScope (rself: rsuper: {
          rocq-core = rsuper.rocq-core.override {
            customOCamlPackages = ocamlPackages;
          };
          coq = rsuper.coq.override { customOCamlPackages = ocamlPackages; };
        });
      })
  ];
  rocqPackages = pkgs.rocqPackages;
  ocamlPackages = rocqPackages.rocq-core.ocamlPackages;

  pyrocq = ocamlPackages.buildDunePackage {
    pname = "pyrocq";
    version = "0.1.0";
    src = pkgs.fetchFromGitHub {
      owner = "LLM4Rocq";
      repo = "pyrocq";
      tag = "0.1.0";
      sha256 = "0m8xvc169lk4ikjgd6jghsls1r40sqfr2rbsynr8xiqx7bnddvl8";
    };
    nativeBuildInputs = [ ocamlPackages.atdgen pkgs.makeWrapper ];
    buildInputs = [ rocqPackages.rocq-core ]
      ++ (with ocamlPackages; [
        findlib
        yojson
        atdgen-runtime
        memprof-limits
      ]);
    doCheck = false;
    # pyrocq-server links Rocq as a library, which looks for the prelude
    # relative to findlib's directory, not where rocq-core installs it.
    postInstall = ''
      wrapProgram $out/bin/pyrocq-server \
        --set-default ROCQLIB ${rocqPackages.rocq-core}/lib/coq
    '';
  };

  # The dependencies of the vo-checker derivation
  # (.nix/coq-overlays/metarocq-vo-checker), to keep in sync with it, and the
  # development tools.
  ocaml5Shell = pkgs.mkShell {
    name = "vo-checker-ocaml${ocamlPackages.ocaml.version}";
    nativeBuildInputs = [
      rocqPackages.rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      ocamlPackages.dune_3
      pyrocq
      rocqPackages.vsrocq-language-server
      ocamlPackages.ocaml-lsp
    ];
    buildInputs = [
      rocqPackages.rocq-core
      rocqPackages.coq
      rocqPackages.stdlib
      rocqPackages.equations
      rocqPackages.ExtLib
      rocqPackages.metarocq-safechecker
    ];
    # The build of this checkout, once `dune build @install` has run: its
    # programs, and the theory for Rocq and findlib (e.g. for
    # `From MetaRocq.VoChecker Require ...` in a file outside theories/)
    shellHook = ''
      _vochecker_install=${toString ./.}/_build/install/default
      export PATH="$_vochecker_install/bin''${PATH:+:$PATH}"
      export OCAMLPATH="$_vochecker_install/lib''${OCAMLPATH:+:$OCAMLPATH}"
      export ROCQPATH="$_vochecker_install/lib/coq/user-contrib''${ROCQPATH:+:$ROCQPATH}''${COQPATH:+:$COQPATH}"
      # Rocq warns about COQPATH, deprecated, which the setup hooks of the Rocq packages
      # set along with ROCQPATH: its directories are in ROCQPATH now
      unset COQPATH
      unset _vochecker_install
    '';
    passthru = {
      inherit pkgs pyrocq;
      inherit (rocqPackages) vsrocq-language-server;
    };
  };
in
if ocaml5 && !(args ? job) then ocaml5Shell
else import ./default.nix ({ inNixShell = true; } // toolboxArgs)
