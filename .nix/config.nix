## The versions of MetaRocq and of CertiRocq that CI builds for a PR, from its
## description: a "MetaRocq: <version>" line, e.g. "MetaRocq: #1401" (a MetaRocq PR)
## or "MetaRocq: 9.1" (a branch), and a "CertiRocq: <version>" line, e.g.
## "CertiRocq: #280" (a CertiRocq PR). Without them (pushes to main, local
## nix-shell), MetaRocq's 9.1 branch and CertiRocq's main branch. The workflow
## passes the description in PR_BODY, and an edit of the description reruns CI.
## CertiRocq does the same for MetaRocq ("MetaRocq: <version>").
let
  prBody = builtins.getEnv "PR_BODY";
  prLines = builtins.filter builtins.isString (builtins.split "\r?\n" prBody);
  versionFor = name: default:
    let
      versionOf = line: builtins.match
        "[[:space:]]*${name}:[[:space:]]*([^[:space:]]+)[[:space:]]*" line;
      versions = builtins.concatMap
        (line: let m = versionOf line; in if m == null then [ ] else m) prLines;
    in if versions == [ ] then default else builtins.head versions;
  metarocqVersion = versionFor "[Mm]eta[Rr]ocq" "9.1";
  certirocqVersion = versionFor "[Cc]erti[Rr]ocq" "main";
in
{
  ## DO NOT CHANGE THIS
  format = "1.0.0";
  ## unless you made an automated or manual update
  ## to another supported format.

  ## The attribute to build from the local sources, with the overlays of
  ## .nix/coq-overlays
  attribute = "metarocq-vo-checker";

  no-rocq-yet = true;

  default-bundle = "default";
  bundles."default" = { coqPackages = {
      coq.override.version = "9.1";
      # Equations by its nixpkgs release name: it is then built with the coq shims
      # (coqc), which dune's coq.theory needs.
      equations.job = false;
      equations.override.version = "1.3.1+9.1";
      ExtLib.job = false;
      ExtLib.override.version = "0.13.0";
      # MetaRocq's 9.1 branch, or the version a PR's description asks for (see
      # metarocqVersion above), built with dune by its overlay in
      # .nix/coq-overlays/metarocq (a copy of CertiRocq's).
      metarocq.job = false;
      metarocq.override.version = metarocqVersion;
      metarocq-safechecker.job = true;
      metarocq-erasure.job = true;

      # CertiRocq, which depends on vo-checker, with the jobs of its own CI: its
      # theories (CertiRocq-theories, into dune's cache, which the other two start
      # from), its packages and their tests (CertiRocq), and the bootstrapped compiler
      # and checker and its compilation of the reader (CertiRocq-bootstrap). The
      # overlays in .nix/coq-overlays/CertiRocq* are copies of those of the CertiRocq
      # version built (see certirocqVersion above): the job certirocq-overlays checks
      # it (.nix/check-certirocq-overlays.sh).
      CertiRocq.job = true;
      CertiRocq.override.version = certirocqVersion;
      CertiRocq-theories.job = true;
      CertiRocq-bootstrap.job = true;
      compcert.job = false;
      compcert.override.version = "3.17";
      wasmcert.job = false;
      wasmcert.override.version = "v2.2.1";
    }; rocqPackages = {
      rocq-core.override.version = "9.1";
    };
  };

  bundles."default".push-branches = ["main"];
  ## After regenerating .github/workflows/nix-action-default.yml with genNixActions:
  ## - replace its pull_request and pull_request_target triggers by a plain, unfiltered
  ##   pull_request one, with the "edited" type, as in MetaRocq and CertiRocq, and add
  ##   back its top-level env PR_BODY (the PR's description, which chooses the
  ##   versions: see above);
  ## - genNixActions does not know that the CertiRocq and CertiRocq-bootstrap jobs
  ##   start from the cache of CertiRocq-theories (an optional argument of the
  ##   overlay): add CertiRocq-theories back to their needs and to their previous CI
  ##   targets, and add back the job certirocq-overlays.

  ## Cachix caches to use in CI
  cachix.coq = { };
  cachix.coq-community = { };
  cachix.metarocq = { };

  cachix.metarocq.authToken = "CACHIX_AUTH_TOKEN";
}
