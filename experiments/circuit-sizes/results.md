# Exact B2 circuit sizes

The tables count functions. The free-output convention gives a complemented input
cost zero. The strict convention charges one gate for it.

## 3 inputs

| Gates | Free output | Seidler | Comparison | Strict | Matpic | Comparison | NPN classes |
| ---: | ---: | ---: | :--- | ---: | ---: | :--- | ---: |
| 0 | 8 | 8 | MATCH | 5 | 5 | MATCH | 2 |
| 1 | 30 | 30 | MATCH | 33 | 33 | MATCH | 2 |
| 2 | 114 | 114 | MATCH | 114 | 114 | MATCH | 5 |
| 3 | 80 | 80 | MATCH | 80 | 80 | MATCH | 3 |
| 4 | 24 | 24 | MATCH | 24 | 24 | MATCH | 2 |
| Total | 256 | 256 | MATCH | 256 | 256 | MATCH | 14 |

## 4 inputs

| Gates | Free output | Knuth | Comparison | Strict | Saarinen | Comparison | NPN classes |
| ---: | ---: | ---: | :--- | ---: | ---: | :--- | ---: |
| 0 | 10 | 10 | MATCH | 6 | 6 | MATCH | 2 |
| 1 | 60 | 60 | MATCH | 64 | 64 | MATCH | 2 |
| 2 | 456 | 456 | MATCH | 456 | 456 | MATCH | 5 |
| 3 | 2,474 | 2,474 | MATCH | 2,474 | 2,474 | MATCH | 20 |
| 4 | 10,624 | 10,624 | MATCH | 10,624 | 10,624 | MATCH | 34 |
| 5 | 24,184 | 24,184 | MATCH | 24,184 | 24,184 | MATCH | 75 |
| 6 | 25,008 | 25,008 | MATCH | 25,008 | 25,008 | MATCH | 72 |
| 7 | 2,720 | 2,720 | MATCH | 2,720 | 2,720 | MATCH | 12 |
| Total | 65,536 | 65,536 | MATCH | 65,536 | 65,536 | MATCH | 222 |

Knuth’s NPN class counts MATCH.

Seidler’s Table 4 also reports four-input counts under the free-output convention.

| Gates | Computed | Seidler | Comparison |
| ---: | ---: | ---: | :--- |
| 0 | 10 | 10 | MATCH |
| 1 | 60 | 60 | MATCH |
| 2 | 456 | 456 | MATCH |
| 3 | 2,474 | 2,474 | MATCH |
| 4 | 10,624 | 10,624 | MATCH |
| 5 | 24,184 | 24,184 | MATCH |
| 6 | 25,008 | 24,784 | MISMATCH |
| 7 | 2,720 | 2,944 | MISMATCH |

Seidler discusses a pruning rule in §2.1 that can discard circuits with
shared gates. The table above compares the reported counts directly.

## Verification

CaDiCaL 1.9.5 and Glucose 4.2.1 (python-sat 1.9.dev26) agreed on
236 SAT and 1,130 UNSAT queries with zero disagreements.
Python checked both circuits for every mapped function. Lean exited 0.
The complete run took 101.515 seconds, including
52.818 seconds for Lean.

```text
'CircuitSizes.checked_4_833e' depends on axioms: [propext, Classical.choice]
'CircuitSizes.checked_4_88ee' depends on axioms: [propext, Classical.choice]
'CircuitSizes.checked_4_9696' depends on axioms: [propext, Classical.choice]
'CircuitSizes.checked_4_aaaa' depends on axioms: [propext, Classical.choice]
Checked 236 representative circuits with decide.
```

Lower bounds depend on the SAT encoding and solver statuses. Lean checked the
representative upper bounds and their gate counts.

## Sources

- Knuth’s four-input C(f) counts and NPN class counts are reproduced in Table I of
  [Haaswijk et al., Classifying Functions with Exact Synthesis](https://si2.epfl.ch/demichel/publications/archive/2017/07965003.pdf#page=1).
  Knuth describes complement-invariant cost and normalized gates under *Optimum chains for n = 4*
  in D. E. Knuth, *The Art of Computer Programming*, Vol. 4A (Addison-Wesley, 2011), §7.1.2.
- The three-input counts and the alternate four-input counts come from Table 4, p. 14 of
  [Seidler, Minimal Circuits for Boolean Functions of Few Variables](https://sites.math.rutgers.edu/~bas312/Research/slp/SLP.pdf#page=14).
- The strict four-input counts are the Gᵢ column of Table 7.2, p. 89. Definition 7.2
  specifies the cost convention in [Saarinen’s thesis](https://repository.royalholloway.ac.uk/file/cab6eeab-8d89-3666-b268-4d52256b2de3/1/RHUL-MA-2009-22.pdf#page=91).
- The strict three-input counts are the left panel of Figure 2 in
  [Matpic, How many gates a truth table needs](https://www.matpic.com/essays/how-many-gates-a-truth-table-needs/#all-of-them-for-three-letters-and-for-four).
