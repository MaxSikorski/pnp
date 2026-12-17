#!/usr/bin/env bash
# Usage: bash scripts/proof-rules.sh [--self-test]
# We run this from the repository root after lake build.
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --self-test ) ]]; then
  echo 'Usage: bash scripts/proof-rules.sh [--self-test]' >&2
  exit 2
fi

scratch=$(mktemp -d ./.proof-rules.XXXXXX)
trap 'rm -rf -- "$scratch"' EXIT

check_source() {
  local file=$1
  if [[ ${file#./} == Challenge.lean ]]; then
    # Challenge.lean states results without proofs, so we allow a gap there as a whole line.
    # Every other rule still holds. We blank those lines to keep the line numbers.
    sed 's/^  sorry$//' "$file" > "$scratch/Challenge.lean" || return 1
    file=$scratch/Challenge.lean
  fi
  # We check comments too. We match sorry, native_decide, skipKernelTC and addDeclWithoutChecking
  # anywhere, and admit and axiom as whole words anywhere on a line, so a modifier cannot hide them.
  # Nothing may import Challenge.lean, because its results are stated and not proved.
  if grep -anEH 'sorry|native_decide|skipKernelTC|addDeclWithoutChecking|(^|[^[:alnum:]_])(admit|axiom)([^[:alnum:]_]|$)|import[[:space:]]+(all[[:space:]]+)?Challenge([^[:alnum:]_.]|$)' "$file" >&2; then
    [[ $file == "$1" ]] || echo "The match is in $1, at the same line." >&2
    echo 'We refuse these words in comments too. Reword the prose if the match is in a comment.' >&2
    return 1
  else
    # We accept only the exit code for no matches. A read error fails the check.
    [[ $? == 1 ]]
  fi
}

check_sources() {
  local file
  if [[ $(git rev-parse --is-inside-work-tree 2>/dev/null) == true ]]; then
    # We check tracked Lean files so local drafts cannot affect the result.
    git ls-files -z -- '*.lean' > "$scratch/files" || return 1
  else
    # In a plain copy we check all Lean files outside hidden folders to skip caches
    # and local notes. We require a character after the dot so we keep the starting folder.
    find . -type d -name '.?*' -prune -o -type f -name '*.lean' -print0 > "$scratch/files" || return 1
  fi
  if [[ ! -s "$scratch/files" ]]; then
    echo 'No Lean files found.' >&2
    return 1
  fi
  files=0
  while IFS= read -r -d '' file; do
    check_source "./${file#./}" || return 1
    files=$((files + 1))
  done < "$scratch/files"
}

check_reports() {
  # We read the requests first, then match each report against the next name in order.
  awk '
    function fail(message) {
      print message > "/dev/stderr"
      failed = 1
      exit 1
    }
    FILENAME == ARGV[1] {
      if ($1 == "#print" && $2 == "axioms") {
        if (NF < 3 || $3 ~ /^--/ || (NF > 3 && $4 !~ /^--/))
          fail(FILENAME ":" FNR ": expected one name in " $0)
        name[++total] = $3
        sourceLine[total] = FNR
      }
      next
    }
    {
      start = FNR
      line = $0
      if (++seen > total)
        fail("Lean output line " start ": extra result or diagnostic: " line)
      prefix = "\047" name[seen] "\047 "
      if (line == prefix "does not depend on any axioms") next
      prefix = prefix "depends on axioms: ["
      if (index(line, prefix) != 1)
        fail("Lean output line " start ": expected " name[seen] ", got: " line)

      # We join wrapped lists before checking every entry, including the last one.
      while (index(line, "]") == 0) {
        if ((getline) <= 0)
          fail("Lean output line " start ": unfinished list: " line)
        if ($0 ~ /^[[:space:]]*$/)
          fail("Lean output line " FNR ": blank line in list for " name[seen])
        line = line " " $0
      }
      if (line !~ /\]$/)
        fail("Lean output line " start ": malformed list: " line)
      list = substr(line, length(prefix) + 1, length(line) - length(prefix) - 1)
      n = split(list, entries, ",")
      if (!n) fail("Lean output line " start ": empty list: " line)
      for (i = 1; i <= n; i++) {
        a = entries[i]
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", a)
        if (a != "propext" && a != "Classical.choice" && a != "Quot.sound")
          fail("Lean output line " start ": unexpected axiom in " line)
      }
    }
    END {
      if (failed) exit 1
      if (!total) fail(ARGV[1] ": no #print axioms requests")
      if (seen != total)
        fail(ARGV[1] ":" sourceLine[seen+1] ": missing report for " name[seen+1])
      print total
    }
  ' "$1" "$2"
}

expect() {
  local label=$1 expected=$2 actual=pass
  shift 2
  "$@" >/dev/null 2>&1 || actual=fail
  if [[ $actual == "$expected" ]]; then
    echo "ok   $label"
  else
    echo "FAIL $label (expected $expected, got $actual)"
    failures=$((failures + 1))
  fi
}

report_case() {
  printf '%s' "$3" > "$scratch/output"
  expect "$1" "$2" check_reports "$scratch/requests" "$scratch/output"
}

source_case() {
  printf '%s\n' "$3" > "$scratch/Test.lean"
  expect "$1" "$2" check_source "$scratch/Test.lean"
}

make_checkout() {
  # We give Git a small index to read without running any Git command that writes.
  local name
  mkdir -p checkout/.git/objects checkout/.git/refs
  echo 'ref: refs/heads/test' > checkout/.git/HEAD
  printf '[user]\n\tname = Test\n\temail = test@example.invalid\n' > checkout/.git/config
  {
    # We list two nine-byte names in Git index version 2.
    printf 'DIRC\0\0\0\2\0\0\0\2'
    for name in Main.lean 'My X.lean'; do
      # We use mode 100644, zero file statistics and the empty blob's hash.
      printf '\0%.0s' {1..24}
      printf '\0\0\x81\xa4'
      printf '\0%.0s' {1..12}
      printf '\xe6\x9d\xe2\x9b\xb2\xd1\xd6\x43\x4b\x8b\x29\xae\x77\x5a\xd8\xc2\xe4\x8c\x53\x91'
      printf '\0\x09%s\0' "$name"
      : > "checkout/$name"
    done
    # We append the SHA-1 checksum of the header and both entries.
    printf '\x2c\x20\xf0\x1d\x83\x75\xa1\xd7\xb3\x01\xc1\xc9\xfe\x15\x75\x7c\xe0\xc0\x5f\xe0'
  } > checkout/.git/index
}

tree_case() {
  local result
  if result=$(cd "./$2" && check_sources 2>&1 && echo "$files"); then
    result="pass ($result files)"
  else
    result="fail: ${result%%$'\n'*}"
  fi
  if [[ $result == "$3" ]]; then
    echo "ok   $1"
  else
    echo "FAIL $1 (expected $3, got $result)"
    failures=$((failures + 1))
  fi
}

if [[ ${1:-} == --self-test ]]; then
  failures=0
  printf '%s\n' '#print axioms P.one' '#print axioms P.two' > "$scratch/requests"
  first="'P.one' depends on axioms: [propext, Classical.choice, Quot.sound]"
  second="'P.two' does not depend on any axioms"
  good="$first"$'\n'"$second"
  report_case 'standard and axiom-free' pass "$good"
  report_case 'wrapped list' pass "'P.one' depends on axioms: [propext,
  Classical.choice,
  Quot.sound]
$second"
  report_case 'sorryAx' fail "${good/Quot.sound/sorryAx}"
  report_case 'extra axiom' fail "${good/propext/propext, Other}"
  report_case 'error' fail "$good"$'\nerror: failed'
  report_case 'warning' fail "$good"$'\nwarning: unexpected'
  report_case 'missing theorem' fail "$first"
  report_case 'extra theorem' fail "$good"$'\n'"'P.three' does not depend on any axioms"
  report_case 'wrong order' fail "$second"$'\n'"$first"
  report_case 'empty output' fail ''
  report_case 'unfinished list' fail "${first%]}"
  : > "$scratch/requests"
  report_case 'no requests' fail ''
  source_case 'sorry' fail 'theorem zz : (1 : Nat) = 2 := by sorry'
  source_case 'exact sorryAx _' fail '  exact sorryAx _'
  source_case 'admit' fail '  admit'
  source_case 'axiom declaration' fail 'axiom foo : False'
  source_case 'private axiom' fail 'private axiom foo : False'
  source_case 'public axiom' fail 'public axiom foo : False'
  source_case 'noncomputable axiom' fail 'noncomputable axiom foo : Nat'
  source_case 'attribute before axiom' fail '@[simp] axiom foo : False'
  source_case 'doc comment before axiom' fail '/-- d -/ axiom foo : False'
  source_case 'axiom after code' fail 'theorem t : True := trivial; axiom bad : False'
  source_case 'addDeclWithoutChecking' fail 'run_cmd Lean.addDeclWithoutChecking d'
  source_case 'axiom with no space before' fail '@[simp]axiom foo : False'
  source_case 'axiom at line end' fail 'private axiom'
  source_case 'native_decide' fail 'theorem t : True := by native_decide'
  source_case 'skipKernelTC' fail 'set_option debug.skipKernelTC true in'
  source_case 'standard axioms comment' pass '-- only the standard axioms'
  source_case 'three standard axioms comment' pass '-- only the three standard axioms'
  source_case 'axiomatic' pass '-- an axiomatic approach'
  source_case 'axiomatic identifier' pass 'def axiomatic := true'
  source_case 'myAxiomCount' pass 'def myAxiomCount := 3'
  source_case 'admittedly' pass '-- admittedly'
  source_case 'private axiom bad' fail 'private axiom bad : False'
  source_case 'noncomputable axiom bad' fail 'noncomputable axiom bad : False'
  source_case 'extern before axiom' fail '@[extern "x"] axiom bad : False'
  source_case 'print axioms Foo' pass '#print axioms Foo'
  source_case 'clean file' pass 'theorem clean : True := by trivial'
  source_case 'print axioms' pass '#print axioms clean'
  source_case 'import Challenge' fail 'import Challenge'
  source_case 'public import all Challenge' fail 'public import all Challenge'
  source_case 'import of a longer name' pass 'import ChallengeNotes'

  # We keep Git from finding the surrounding checkout when we test a plain copy.
  cd "$scratch"
  scratch=$(pwd -P)
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR
  export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
  export GIT_CEILING_DIRECTORIES="$scratch"
  make_checkout
  bad='theorem unfinished : True := by sorry'
  echo "$bad" > checkout/Main.lean
  tree_case 'tracked gap' checkout "fail: ./Main.lean:1:$bad"
  mv checkout/Main.lean checkout/extra.lean
  : > checkout/Main.lean
  tree_case 'untracked gap' checkout 'pass (2 files)'
  mkdir checkout/.notes
  mv checkout/extra.lean checkout/.notes/x.lean
  tree_case 'untracked hidden folder' checkout 'pass (2 files)'
  mv checkout/.notes/x.lean 'checkout/My X.lean'
  tree_case 'tracked name with a space' checkout "fail: ./My X.lean:1:$bad"

  mkdir -p copy/sub
  tree_case 'no Lean files' copy 'fail: No Lean files found.'
  echo "$bad" > copy/sub/x.lean
  tree_case 'gap in a plain copy' copy "fail: ./sub/x.lean:1:$bad"
  : > copy/sub/x.lean
  : > 'copy/Another file.lean'
  tree_case 'plain copy file count' copy 'pass (2 files)'
  mkdir copy/.notes copy/sub/.cache
  echo "$bad" > copy/.notes/x.lean
  echo "$bad" > copy/sub/.cache/x.lean
  tree_case 'hidden folders at both depths' copy 'pass (2 files)'
  printf '%s\n' 'theorem t : True := by' '  sorry' > copy/Challenge.lean
  tree_case 'stated gap in Challenge.lean' copy 'pass (3 files)'
  echo "$bad" >> copy/Challenge.lean
  tree_case 'gap inside a line of Challenge.lean' copy "fail: $scratch/Challenge.lean:3:$bad"
  printf '%s\n' '  sorry' 'axiom bad : False' > copy/Challenge.lean
  tree_case 'axiom in Challenge.lean' copy "fail: $scratch/Challenge.lean:2:axiom bad : False"
  : > copy/Challenge.lean
  echo '  sorry' > copy/sub/Challenge.lean
  tree_case 'Challenge.lean in another folder' copy 'fail: ./sub/Challenge.lean:1:  sorry'
  exit "$failures"
fi

check_sources

# We keep both output streams, including warnings and blank lines.
if ! lake env lean scripts/Axioms.lean > "$scratch/output" 2>&1; then
  cat "$scratch/output" >&2
  echo 'lake env lean scripts/Axioms.lean failed' >&2
  exit 1
fi
theorems=$(check_reports scripts/Axioms.lean "$scratch/output")
echo "Checked $theorems theorems. Allowed axioms: propext, Classical.choice, Quot.sound. Searched $files Lean files."
