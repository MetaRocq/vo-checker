#!/bin/sh
# The tests of the programs voreader and vochk ($VOREADER, $VOCHK), on the .vo files of
# Rocq's Corelib (rocq c -where):
# - each file is read through every layer of the reader, and written back identical,
#   with the MD5 digests of its segments (voreader -w);
# - the translation to MetaRocq of the first libraries of Corelib (voreader -t);
# - the check of those up to Corelib.Init.Datatypes with MetaRocq's safe checker
#   (vochk), which needs --eta: without it, it fails on Corelib.Init.Logic.ex_rect.
#   (Corelib.Init.Specif is not checked: eq_sigT_uncurried_iff does not pass, with
#   CertiRocq's compilation of vochk as well.)
set -u
VOREADER=${VOREADER:?VOREADER must be the program voreader}
VOCHK=${VOCHK:?VOCHK must be the program vochk}
CORELIB=$(rocq c -where)/theories
INIT=$CORELIB/Init
# The decoding of terms recurses on their depth
ulimit -s 65520 2>/dev/null || ulimit -s hard
FAILED=0
check() {
  if [ "$2" = ok ]; then echo "PASS $1"; else echo "FAIL $1" >&2; FAILED=1; fi
}

n=0; bad=0
for f in $(find "$CORELIB" -name '*.vo' | sort); do
  n=$((n + 1))
  out=$("$VOREADER" -w "$f" | grep -v '^Time taken')
  if ! echo "$out" | grep -qx "$f: identical" \
     || echo "$out" | grep -v "^$f: identical$" | grep -qv 'identical, md5 matches$'; then
    bad=$((bad + 1)); echo "$out" >&2
  fi
done
[ "$n" -gt 0 ] && [ "$bad" -eq 0 ] && r=ok || r=failed
check "voreader -w: $n files of Corelib written back identical, $bad not" $r

LIBS="$INIT/Notations.vo $INIT/Ltac.vo $INIT/Logic.vo $INIT/Datatypes.vo"
# shellcheck disable=SC2086 # LIBS is a list of files
lines=$("$VOREADER" -t $LIBS "$INIT/Specif.vo" | grep -vc '^Time taken')
[ "$lines" -gt 0 ] && r=ok || r=failed
check "voreader -t: $lines declarations of Corelib.Init.Specif translated" $r

# shellcheck disable=SC2086
"$VOCHK" --eta $LIBS > vochk.out 2>&1 && grep -qx 'vochk: the environment is well-formed' vochk.out \
  && r=ok || { r=failed; cat vochk.out >&2; }
check "vochk --eta: Corelib.Init up to Datatypes is well-formed" $r
# shellcheck disable=SC2086
"$VOCHK" -j 2 --eta $LIBS > vochk.out 2>&1 && r=ok || { r=failed; cat vochk.out >&2; }
check "vochk -j 2 --eta" $r
# shellcheck disable=SC2086
if "$VOCHK" $LIBS > vochk.out 2>&1; then r=failed; cat vochk.out >&2
else grep -q 'Corelib.Init.Logic.ex_rect\|ex_rect' vochk.out && r=ok || { r=failed; cat vochk.out >&2; }; fi
check "vochk without --eta: ex_rect is rejected" $r
exit $FAILED
