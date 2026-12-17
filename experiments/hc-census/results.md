# Hamiltonian-cycle circuit census

Cells give size or inclusive bounds, with runtime in seconds.
Each cell includes the shared restriction check and Boolean SAT time.

| m | F | D | B |
| --- | --- | --- | --- |
| 2 | 1 (0.048 s) | 1 (0.048 s) | 1 (0.048 s) |
| 3 | 5 (0.093 s) | 5 (0.092 s) | 5 (0.092 s) |
| 4 | [18, 20] (122.593 s) | [18, 20] (242.602 s) | [18, 20] (122.593 s) |

Total census wall time was 242.802 s.

## SAT queries

| m | Measure | k | Result | Seconds | Limit (s) | Rows | Solver calls |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | B | 0 | UNSAT | 0.029 | 60.0 | 4 | 1 |
| 2 | B | 1 | SAT | 0.019 | 60.0 | 4 | 1 |
| 3 | B | 4 | UNSAT | 0.048 | 60.0 | 64 | 1 |
| 3 | B | 5 | SAT | 0.044 | 60.0 | 64 | 1 |
| 4 | B | 11 | UNSAT | 1.767 | 60.0 | 32 | 1 |
| 4 | B | 18 | timeout | 60.013 | 60.0 | — | — |
| 4 | B | 19 | timeout | 60.005 | 60.0 | — | — |
| 4 | D | 18 | timeout | 60.004 | 60.0 | — | — |
| 4 | D | 19 | timeout | 60.005 | 60.0 | — | — |

## Upper-bound circuits

### m = 2 (F, D, B)

```text
g0 = x12 AND x21
output = g0
```

### m = 3 (F, D, B)

```text
g0 = x12 AND x23
g1 = g0 AND x31
g2 = x13 AND x21
g3 = g2 AND x32
g4 = g1 XOR g3
output = g4
```

### m = 4 (F, D, B)

```text
g0 = x23 AND x34
g1 = g0 AND x41
g2 = x24 AND x31
g3 = g2 AND x43
g4 = g1 XOR g3
g5 = x12 AND g4
g6 = x24 AND x32
g7 = g6 AND x41
g8 = x21 AND x34
g9 = g8 AND x42
g10 = g7 XOR g9
g11 = x13 AND g10
g12 = x23 AND x31
g13 = g12 AND x42
g14 = x21 AND x32
g15 = g14 AND x43
g16 = g13 XOR g15
g17 = x14 AND g16
g18 = g5 XOR g11
g19 = g18 XOR g17
output = g19
```
