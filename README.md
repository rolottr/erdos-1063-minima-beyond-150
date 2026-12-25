# Erdős Problem #1063 — 13 New Exact Dual-Certified Minima $n_k$ Beyond $k = 150$ (OEIS A389360)

## Problem Statement
For $k \ge 2$, Erdős–Selfridge (Erdős Problem #<!-- const:problem -->1063<!-- /const -->) asks for the least integer $n_k \ge 2k$ (OEIS <!-- const:oeis -->A389360<!-- /const -->) such that at least $k - 1$ of the $k$ consecutive factors $n, n-1, \dots, n-k+1$ divide $\binom{n}{k}$ (since all $k$ cannot divide $\binom{n}{k}$ simultaneously for $n \ge 2k$).

## Summary of Results (Contiguous Frontier Extended from $k=150$ to $k=164$, Plus $k=166, 169$)
Prior work established exact $n_k$ for all $k \le 140$ plus primes $149, 151, 157, 163, 167$ (`Paulee314/erdos1063`), and for composite $k = 141\dots 148, 150$ (`helguera13/erdos-1063`), leaving the contiguous frontier at $k =$ <!-- const:prior_contiguous_limit -->150<!-- /const --> and all composite $k \ge 152$ open.

Using two completely independent 128-bit Meet-in-the-Middle Additive-CRT C++20 engines (Engine A: density-ordered exception loop, descending-size balanced MITM partition, direct Kummer verification; Engine B: reverse exception loop, prime-value alternating MITM partition, Legendre-formula verification; independent blind auto-doubling upper bounds), we reproduce baselines $k = 148, 150$ identically and certify **<!-- const:new_terms_count -->13<!-- /const --> brand-new exact composite minima $n_k$**, extending the complete gap-free contiguous frontier to **$k =$ <!-- const:new_contiguous_limit -->164<!-- /const -->** (combined with the known primes $151, 157, 163$) and certifying $k = 166$ and $k = 169$:

| $k$ | Status | Exact certified $n_k$ | Exception $e$ | Engine A (s) | Engine B (s) |
|---:|:---|---:|---:|---:|---:|
| 148 | Baseline (`helguera13`) | `9861606553101110511627` | 11 | 16.25 | 19.08 |
| 150 | Baseline (`helguera13`) | `635423693674165401600036` | 36 | 2.24 | 2.27 |
| **152** | **NEW** | `<!-- const:n_152 -->108134541121419703320651<!-- /const -->` | **75** | 12.61 | 8.70 |
| **153** | **NEW** | `<!-- const:n_153 -->391064794734103732836752<!-- /const -->` | **32** | 16.40 | 31.82 |
| **154** | **NEW** | `<!-- const:n_154 -->6522652645853876376768153<!-- /const -->` | **153** | 3.01 | 4.47 |
| **155** | **NEW** | `<!-- const:n_155 -->67165651568224567200150<!-- /const -->` | **150** | 20.53 | 28.03 |
| **156** | **NEW** | `<!-- const:n_156 -->12793466329289623819086400<!-- /const -->` | **64** | 91.72 | 79.57 |
| **158** | **NEW** | `<!-- const:n_158 -->12236165221367974772250<!-- /const -->` | **26** | 50.86 | 61.80 |
| **159** | **NEW** | `<!-- const:n_159 -->42879517288431168217756<!-- /const -->` | **139** | 68.74 | 73.08 |
| **160** | **NEW** | `<!-- const:n_160 -->377570079636945597440130<!-- /const -->` | **130** | 26.89 | 27.59 |
| **161** | **NEW** | `<!-- const:n_161 -->179252795836058579679880<!-- /const -->` | **136** | 12.61 | 13.09 |
| **162** | **NEW** | `<!-- const:n_162 -->2253175112616508152225881<!-- /const -->` | **89** | 52.73 | 55.68 |
| **164** | **NEW** | `<!-- const:n_164 -->1309228660134146703396907<!-- /const -->` | **43** | 31.44 | 54.40 |
| **166** | **NEW** | `<!-- const:n_166 -->16605647833900702261537875<!-- /const -->` | **83** | 63.95 | 57.95 |
| **169** | **NEW** | `<!-- const:n_169 -->141625896235483157452416<!-- /const -->` | **163** | 58.76 | 38.41 |

## Completeness Proof Sketch
Fix $k \ge 2$ and exception index $e \in \{0,\dots,k-1\}$. For every prime $p \le k$:
1. If $p > k/2$: $v_p(k!) = 1$, and $(n-j)\mid\binom{n}{k}$ for all $j\neq e$ at $p$ iff $n \bmod p \in [0, k\bmod p - 1]$ or $n \equiv e \pmod p$.
2. If $\sqrt{k} < p \le k/2$: $v_p(k!) = \lfloor k/p\rfloor \ge 2$, and the condition holds iff $n \bmod p \in [0, k\bmod p - 1]$ or $n \equiv e \pmod{p^2}$ (in particular, whenever $p \mid k$, $n \equiv e \pmod{p^2}$ is uniquely forced).
3. If $p \le \sqrt{k}$: let $P = p^t$ be the least power $\ge k$. Checking all $r \in [0, P)$ yields an exact necessary residue set mod $P$ (or mod $p^{t+\Delta}$ when $r = e$ is the unique valid residue).

Splitting the tightest prime-power moduli (product $M_{\text{tot}} \le 2^{124}$) into balanced halves $A$ and $B$ via exact additive CRT basis weights enumerates **every** integer $n \in [2k, \text{UB})$ satisfying those necessary congruences via binary search (`lower_bound`) on $A$, with zero missed candidates. Every hit is checked against all primes $p \le k$ using exact Kummer/Legendre valuations.

## Verification
```sh
python3 verify.py
python3 verify.py --self-test
```
Both commands use Python 3 standard library only and finish in `< 1 s`.
