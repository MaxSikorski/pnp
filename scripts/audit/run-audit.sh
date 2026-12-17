#!/usr/bin/env bash
set -euo pipefail

check_axioms() {
  awk -v expected="$1" '
    function finish(line,   n, axioms, i, axiom) {
      if (line !~ /^\047[^\047]+\047 depends on axioms: \[[^]]*\]$/) {
        print "Invalid axiom report: " line
        failed = 1
        return
      }
      count++
      sub(/^[^[]*\[/, "", line)
      sub(/\]$/, "", line)
      n = split(line, axioms, ",")
      for (i = 1; i <= n; i++) {
        axiom = axioms[i]
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", axiom)
        if (axiom != "propext" && axiom != "Classical.choice" && axiom != "Quot.sound") {
          print "Unexpected axiom: " axiom
          failed = 1
        }
      }
    }
    report != "" && /^[[:space:]]/ {
      report = report $0
      if (report ~ /\]$/) { finish(report); report = "" }
      next
    }
    report != "" { finish(report); report = "" }
    /^\047[^\047]+\047 does not depend on any axioms$/ { count++; next }
    /^\047[^\047]+\047 depends on axioms: \[/ {
      if (/\]$/) finish($0)
      else report = $0
      next
    }
    { print "Unexpected Lean output: " $0; failed = 1 }
    END {
      if (report != "") finish(report)
      if (count != expected) {
        printf "Expected %d axiom reports, got %d\n", expected, count
        failed = 1
      }
      exit failed
    }
  ' >&2
}

if [[ $# -eq 1 && $1 == --self-test ]]; then
  printf '%s\n' "'good' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    | check_axioms 1
  printf '%s\n' "'wrapped' depends on axioms: [propext," ' Classical.choice,' ' Quot.sound]' \
    | check_axioms 1
  printf '%s\n' "'good' does not depend on any axioms" | check_axioms 1
  if printf '%s\n' "'bad' depends on axioms: [propext, sorryAx]" | check_axioms 1 2>/dev/null; then
    printf '%s\n' 'Self-test failed: sorryAx was accepted.' >&2
    exit 1
  fi
  if check_axioms 1 </dev/null 2>/dev/null; then
    printf '%s\n' 'Self-test failed: missing axiom output was accepted.' >&2
    exit 1
  fi
  printf '%s\n' 'Self-test passed: standard and axiom-free reports accepted, sorryAx and missing reports rejected.'
  exit 0
fi
if [[ $# -ne 0 ]]; then
  printf '%s\n' 'Usage: bash scripts/audit/run-audit.sh [--self-test]' >&2
  exit 2
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
audit_dir=scripts/audit
bin="$(lake env printenv LEAN_SYSROOT)/bin"
for tool in leanexport nanoda_bin; do
  if [[ ! -x "$bin/$tool" ]]; then
    printf 'Missing checker executable: %s\n' "$bin/$tool" >&2
    exit 1
  fi
done

check_lean_file() {
  local file="$1" expected output
  expected="$(grep -c '^#print axioms ' "$file")"
  if ! output="$(lake env lean "$file" 2>&1)"; then
    printf '%s\n' "$output" >&2
    return 1
  fi
  if ! printf '%s\n' "$output" | check_axioms "$expected"; then
    printf '%s\n' "$output" >&2
    return 1
  fi
  printf '%s passed: %s axiom reports, standard axioms only.\n' "${file##*/}" "$expected"
}

replay() {
  local label="$1" modules="$2" started=$SECONDS
  shift 2
  printf '%s kernel replay\n' "$label"
  lake env lean --run "$audit_dir/Replay.lean" "$modules" "$@"
  printf '%s replay elapsed: %ss\n' "$label" "$((SECONDS - started))"
}

independent_check() {
  local label="$1" modules="$2" started=$SECONDS output
  local -a imports
  shift 2
  IFS=, read -r -a imports < <(printf '%s\n' "$modules")
  printf '%s nanoda\n' "$label"
  if ! output="$(
    lake env "$bin/leanexport" "${imports[@]}" -- "$@" | "$bin/nanoda_bin" "$audit_dir/nanoda.json"
  )"; then
    printf '%s\n' "$output" >&2
    return 1
  fi
  printf '%s\n' "$output"
  if ! printf '%s\n' "$output" | grep -E '^Checked [1-9][0-9]* declarations with no errors' \
      >/dev/null; then
    printf 'Missing nanoda success message for %s.\n' "$label" >&2
    return 1
  fi
  printf '%s nanoda elapsed: %ss\n' "$label" "$((SECONDS - started))"
}

fine_grained=CslibFrontier.Computability.Complexity.FineGrained
eth_modules="$fine_grained.CountingNativeEndpoint,$fine_grained.Exponents,$fine_grained.SatisfiabilityHypothesis"
eth_theorems=(
  Cslib.Complexity.CountingNativeEndpoint.not_ETH
  Cslib.Complexity.CountingNativeEndpoint.not_SETH
  Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT
  Cslib.Complexity.CountingNativeEndpoint.satExponent_eq_zero
  Cslib.Complexity.CountingNativeEndpoint.exists_declaredCounter
  Cslib.Complexity.ETH_iff_satExponent_pos
  Cslib.Complexity.SH.P_ne_NP
  Cslib.Complexity.SH.ThreeSAT_notMem_P
)
vp_module=CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
vp_theorems=(
  Cslib.Circuits.Arithmetic.VP_ssubset_VNP
  Cslib.Circuits.Arithmetic.size_gt_of_charP
)
enp_module=CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
enp_theorem=Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity

started=$SECONDS
check_lean_file "$audit_dir/AuditAxioms.lean"
check_lean_file "$audit_dir/AuditPins.lean"
replay 'ETH/SH' "$eth_modules" "${eth_theorems[@]}" Cslib.Complexity.SH
replay 'VP/VNP' "$vp_module" "${vp_theorems[@]}"
replay 'E^NP' "$enp_module" "$enp_theorem"
independent_check 'ETH/SH' "$eth_modules" "${eth_theorems[@]}"
independent_check 'ETH model counter' "$fine_grained.CountingNativeModelCount" \
  Cslib.Complexity.CountingNativeEndpoint.exists_modelCounter
independent_check 'VP/VNP' "$vp_module" "${vp_theorems[@]}"
independent_check 'E^NP' "$enp_module" "$enp_theorem"
printf 'Audit passed: axiom checks, pins, 3 kernel replays, 4 nanoda checks (%ss).\n' \
  "$((SECONDS - started))"
