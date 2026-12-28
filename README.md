# Maximal Tensor Rank of Complex 2 × m × n Tensors

## Overview & Original Problem
For a complex 3-tensor $T \in \mathbb{C}^{2 \times m \times n}$ (equivalently, a pair of $m \times n$ complex matrices $(A, B)$), its canonical polyadic (CP) rank is the minimum number of rank-1 tensors summing to $T$. The maximal rank $\operatorname{mrank}(2, m, n)$ over $\mathbb{C}$ was determined independently by JáJá (1979) and Atkinson–Stephens (1979), and is cited as equation (5.13) in Friedland (2012, arXiv:0805.3777) and equation (4.9) in Bruzda–Friedland–Życzkowski (2024): for all integers $2 \le m \le n$,
$$\operatorname{mrank}(2, m, n) = m + \min\!\bigl(m, \lfloor n/2 \rfloor\bigr).$$

## Formalized Statement(s)
Target declaration(s) adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) (commit `017f9f77ee753c7a00de0171c9f73a19832b4e89`):
- `Arxiv.«0805.3777».isMaxRank_two`

- **Scope**: Full proof of the exact maximal CP rank equality `IsMaxRank [2, m, n] (m + min m (n / 2))` for all `2 ≤ m ≤ n`.
- **Conditionality**: Unconditional.

## Mathematical Sources & Existing Formalizations
- **Original Proof**:
  - J. JáJá, *Optimal evaluation of pairs of bilinear forms*, SIAM J. Comput. 8 (1979), 443–462, [doi:10.1137/0208037](https://doi.org/10.1137/0208037).
  - M. D. Atkinson & N. M. Stephens, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra Appl. 27 (1979), 1–8, [doi:10.1016/0024-3795(79)90026-0](https://doi.org/10.1016/0024-3795(79)90026-0).
  - S. Friedland, *On the generic and typical ranks of 3-tensors*, Linear Algebra Appl. 436 (2012), 478–497, [doi:10.1016/j.laa.2011.05.008](https://doi.org/10.1016/j.laa.2011.05.008), [arXiv:0805.3777](https://arxiv.org/abs/0805.3777), eq. (5.13).
  - W. Bruzda, S. Friedland & K. Życzkowski, *Rank of a tensor and quantum entanglement*, Linear Multilinear Algebra 72 (2024), 1796–1859, [doi:10.1080/03081087.2023.2211717](https://doi.org/10.1080/03081087.2023.2211717), eq. (4.9).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` (commit `017f9f77ee753c7a00de0171c9f73a19832b4e89`).
- **Existing Lean Formalizations**: None known for `Arxiv.«0805.3777».isMaxRank_two` at commit `017f9f77ee753c7a00de0171c9f73a19832b4e89` (the companion square-slice upper bound `cprank_le_of_square_slices` was formalized separately in `dumbjack/tensor-rank-square-slices-lean`).

## Proof Strategy
The proof in `Solution.lean` is self-contained over Mathlib (3,611 lines, 0 `sorry`s, standard axioms only) and organized into five parts:
1. **Matrix-Pair Equivalence (`PairRankLe`)**: Establishes the exact bidirectional correspondence `pairRankLe_iff_cprank_le` between `Holor.cprank T ≤ r` for $T \in \mathbb{C}^{2 \times m \times n}$ and simultaneous rank-$r$ decompositions of its two $m \times n$ slices $(A, B)$, together with invariance under transposition, slice combinations, and bilateral matrix multiplication, plus the $2m$ upper bound `pairRankLe_two_mul`.
2. **Exact Lower Bound (`lower_bound_exists`)**:
   - When $n \ge 2m$, the concatenated pair $([I_m \mid 0], [0 \mid I_m])$ has CP rank $\ge 2m$ via linear independence of the $2m$ standard basis slices.
   - When $m \le n < 2m$, setting $a = n - m$ and $b = \lfloor (m - a) / 2 \rfloor$, we construct $A = [I_m \mid 0]$ and $B$ combining $a$ unit columns in the last $a$ columns with $b$ nilpotent $2 \times 2$ Jordan blocks in the remaining $m - a$ rows. Eliminating $a$ rank-1 terms supported on the last $a$ columns yields a square pair $(I_m, N)$ of rank $\le r - a$ whose intersection $\operatorname{range}(N) \cap \ker(N)$ has dimension $\ge b$, giving $r - a \ge m + b$ via the rank-nullity bound `pairRankLe_id_lower_bound`, hence $r \ge m + \lfloor n/2 \rfloor$.
3. **Square Case Upper Bound (`pairRankLe_id_square`)**: Proves `PairRankLe 1 M (r + r / 2)` for every $M \in \mathbb{C}^{r \times r}$ by strong induction on $r$: every cyclic shift matrix has pair rank $\le r + 1$ via Vandermonde diagonalization at $r$-th roots of unity, Jordan nilpotent blocks of size $s$ have pair rank $\le s + 1$ (and $\le 1$ for $s = 1$), and Fitting decomposition $V = \ker(M - \lambda I)^r \oplus \operatorname{range}(M - \lambda I)^r$ splits off nilpotent blocks inductively.
4. **Controllability, Heymann's Lemma & Pole Placement (`heymann_single_input`, `single_input_pole_placement`, `pairRankLe_full_row_rank_ctrl`)**: For a full-row-rank pair $([I_m \mid 0], [B_{11} \mid B_{12}])$ with $k \ge 1$ and $\ker(B_{12}) = 0$, we split $\mathbb{C}^m = W \oplus W'$ where $W = \bigvee_j B_{11}^j(\operatorname{range} B_{12})$ is the controllable subspace of dimension $d \ge k$. On $W$, Heymann's Lemma reduces $(C_1, D_1)$ to a single-input controllable pair, and explicit controllable-canonical pole placement assigns $d$ distinct eigenvalues $\mu_t$ strictly outside the spectrum of the uncontrollable block $C_3$. A row-wise diagonal Sylvester solution $\operatorname{diag}(\mu) Y - Y C_3 = -E^{-1} C_2$ decouples the blocks into a diagonal $d \times d$ part (rank $d$), the $k$ input columns (rank $k$), and the square $m_2 \times m_2$ block $(I_{m_2}, C_3)$ (rank $m_2 + \lfloor m_2 / 2 \rfloor$), totaling $d + k + m_2 + \lfloor m_2 / 2 \rfloor \le m + \lfloor (m + k)/2 \rfloor$.
5. **General Rectangular Upper Bound (`pairRankLe_upper_general`) & Assembly (`isMaxRank_two`)**: Strong induction on $m + n$ peels off a zero row of $A$ (cost $+1$) if $\ker(A^T) \ne 0$, reduces to $([I_m \mid 0], [B_{11} \mid B_{12}])$ when $A$ has full row rank, and dispatches to `pairRankLe_id_square` ($k = 0$), column dropping on $\ker(B_{12}) \ne 0$, or `pairRankLe_full_row_rank_ctrl` ($\ker(B_{12}) = 0$). Combining `pairRankLe_two_mul`, `pairRankLe_upper_general`, and `lower_bound_exists` concludes `isMaxRank_two`.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
