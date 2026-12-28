module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/Arxiv/0805.3777/TensorRank.lean

Lean 4 formalization of the exact maximal CP rank of complex `2 × m × n` tensors (`2 ≤ m ≤ n`):
`mrank(2, m, n) = m + min(m, ⌊n / 2⌋)`.
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

section TensorRankTwo

open Matrix Submodule

/-! ### Part 1: Matrix-pair representation of `Holor ℂ [2, m, n]` -/

private def slice0 {m n : ℕ} (T : Holor ℂ [2, m, n]) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => T ⟨[0, i.val, j.val], by simp [i.isLt, j.isLt]⟩

private def slice1 {m n : ℕ} (T : Holor ℂ [2, m, n]) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => T ⟨[1, i.val, j.val], by simp [i.isLt, j.isLt]⟩

private def ofSlices {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : Holor ℂ [2, m, n] :=
  fun idx =>
    match idx with
    | ⟨[k, i, j], h⟩ =>
      have hi : i < m := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
      have hj : j < n := (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).2).1
      if k = 0 then A ⟨i, hi⟩ ⟨j, hj⟩ else B ⟨i, hi⟩ ⟨j, hj⟩

private lemma slice0_ofSlices {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    slice0 (ofSlices A B) = A := by
  ext i j
  simp [slice0, ofSlices]

private lemma slice1_ofSlices {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    slice1 (ofSlices A B) = B := by
  ext i j
  simp [slice1, ofSlices]

private lemma ofSlices_slices {m n : ℕ} (T : Holor ℂ [2, m, n]) :
    ofSlices (slice0 T) (slice1 T) = T := by
  funext ⟨l, hl⟩
  match l, hl with
  | [k, i, j], h =>
    have hk : k < 2 := (List.forall₂_cons.mp h).1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [ofSlices, slice0, slice1]

private lemma ofSlices_zero {m n : ℕ} :
    ofSlices (0 : Matrix (Fin m) (Fin n) ℂ) 0 = 0 := by
  funext ⟨l, hl⟩
  match l, hl with
  | [k, i, j], h =>
    by_cases hk : k = 0 <;> simp [ofSlices, hk] <;> rfl

private lemma ofSlices_add {m n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin m) (Fin n) ℂ) :
    ofSlices (A₁ + A₂) (B₁ + B₂) = ofSlices A₁ B₁ + ofSlices A₂ B₂ := by
  funext ⟨l, hl⟩
  match l, hl with
  | [k, i, j], h =>
    change ofSlices (A₁ + A₂) (B₁ + B₂) ⟨[k, i, j], h⟩ =
      ofSlices A₁ B₁ ⟨[k, i, j], h⟩ + ofSlices A₂ B₂ ⟨[k, i, j], h⟩
    by_cases hk : k = 0 <;> simp [ofSlices, hk]

private lemma cprankMax1_ofSlices_rank1 {m n : ℕ} (α β : ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    Holor.CPRankMax1 (ofSlices (α • vecMulVec u v) (β • vecMulVec u v)) := by
  let a : Holor ℂ [2] := fun ⟨l, h⟩ =>
    match l, h with
    | [k], _ => if k = 0 then α else β
  let b : Holor ℂ [m] := fun ⟨l, h⟩ =>
    match l, h with
    | [i], hi => u ⟨i, (List.forall₂_cons.mp hi).1⟩
  let c : Holor ℂ [n] := fun ⟨l, h⟩ =>
    match l, h with
    | [j], hj => v ⟨j, (List.forall₂_cons.mp hj).1⟩
  let d : Holor ℂ [] := fun _ => 1
  have h1 : Holor.CPRankMax1 (a.mul (b.mul (c.mul d))) :=
    Holor.CPRankMax1.cons a _
      (Holor.CPRankMax1.cons b _ (Holor.CPRankMax1.cons c _ (Holor.CPRankMax1.nil d)))
  have heq : a.mul (b.mul (c.mul d)) = ofSlices (α • vecMulVec u v) (β • vecMulVec u v) := by
    funext ⟨l, hl⟩
    match l, hl with
    | [k, i, j], h =>
      by_cases hk : k = 0 <;>
        simp [Holor.mul, HolorIndex.take, HolorIndex.drop, a, b, c, d, ofSlices, vecMulVec, hk]
  rwa [← heq]

/-- `PairRankLe A B r` means `(A, B)` is a sum of at most `r` common rank-1 terms. -/
private def PairRankLe {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ) (α β : Fin r → ℂ),
    A = ∑ t : Fin r, α t • vecMulVec (u t) (v t) ∧
    B = ∑ t : Fin r, β t • vecMulVec (u t) (v t)

private lemma pairRankLe_zero {m n : ℕ} :
    PairRankLe (0 : Matrix (Fin m) (Fin n) ℂ) 0 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, by simp⟩

private lemma pairRankLe_rank1 {m n : ℕ} (α β : ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) :
    PairRankLe (α • vecMulVec u v) (β • vecMulVec u v) 1 :=
  ⟨fun _ => u, fun _ => v, fun _ => α, fun _ => β, by simp, by simp⟩

private lemma pairRankLe_add {m n r₁ r₂ : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin m) (Fin n) ℂ}
    (h₁ : PairRankLe A₁ B₁ r₁) (h₂ : PairRankLe A₂ B₂ r₂) :
    PairRankLe (A₁ + A₂) (B₁ + B₂) (r₁ + r₂) := by
  rcases h₁ with ⟨u₁, v₁, α₁, β₁, hA₁, hB₁⟩
  rcases h₂ with ⟨u₂, v₂, α₂, β₂, hA₂, hB₂⟩
  refine ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, Fin.append α₁ α₂, Fin.append β₁ β₂, ?_, ?_⟩
  · rw [Fin.sum_univ_add, hA₁, hA₂]
    simp [Fin.append_left, Fin.append_right]
  · rw [Fin.sum_univ_add, hB₁, hB₂]
    simp [Fin.append_left, Fin.append_right]

private lemma pairRankLe_mono {m n r₁ r₂ : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : PairRankLe A B r₁) (hle : r₁ ≤ r₂) : PairRankLe A B r₂ := by
  have hsub : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_of_le hle
  rw [← hsub]
  rcases h with ⟨u, v, α, β, hA, hB⟩
  refine ⟨Fin.append u (fun _ _ => 0), Fin.append v (fun _ _ => 0),
    Fin.append α (fun _ => 0), Fin.append β (fun _ => 0), ?_, ?_⟩
  · rw [Fin.sum_univ_add, hA]; simp [Fin.append_left, Fin.append_right]
  · rw [Fin.sum_univ_add, hB]; simp [Fin.append_left, Fin.append_right]

private lemma pairRankLe_of_cprankMax1 {m n : ℕ} {T : Holor ℂ [2, m, n]}
    (h : Holor.CPRankMax1 T) : PairRankLe (slice0 T) (slice1 T) 1 := by
  cases h with
  | cons a y hy =>
    cases hy with
    | cons b z hz =>
      cases hz with
      | cons c w hw =>
        let α : ℂ := a ⟨[0], by simp⟩ * w ⟨[], List.Forall₂.nil⟩
        let β : ℂ := a ⟨[1], by simp⟩ * w ⟨[], List.Forall₂.nil⟩
        let u : Fin m → ℂ := fun i => b ⟨[i.val], by simp [i.isLt]⟩
        let v : Fin n → ℂ := fun j => c ⟨[j.val], by simp [j.isLt]⟩
        refine ⟨fun _ => u, fun _ => v, fun _ => α, fun _ => β, ?_, ?_⟩
        · ext i j
          simp [slice0, α, u, v, Holor.mul, HolorIndex.take, HolorIndex.drop, vecMulVec_apply]
          ring
        · ext i j
          simp [slice1, β, u, v, Holor.mul, HolorIndex.take, HolorIndex.drop, vecMulVec_apply]
          ring

private lemma pairRankLe_of_cprankMax {m n r : ℕ} {T : Holor ℂ [2, m, n]}
    (h : Holor.CPRankMax r T) : PairRankLe (slice0 T) (slice1 T) r := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      have h0 : slice0 (0 : Holor ℂ [2, m, n]) = 0 := by ext i j; rfl
      have h1 : slice1 (0 : Holor ℂ [2, m, n]) = 0 := by ext i j; rfl
      rw [h0, h1]
      exact pairRankLe_zero
  | succ r ih =>
    cases h with
    | succ _ _ _ hx hy =>
      have hs0 : ∀ u v : Holor ℂ [2, m, n], slice0 (u + v) = slice0 u + slice0 v := fun _ _ => rfl
      have hs1 : ∀ u v : Holor ℂ [2, m, n], slice1 (u + v) = slice1 u + slice1 v := fun _ _ => rfl
      rw [hs0, hs1, Nat.add_comm]
      exact pairRankLe_add (pairRankLe_of_cprankMax1 hx) (ih hy)

private lemma cprankMax_of_pairRankLe {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : PairRankLe A B r) : Holor.CPRankMax r (ofSlices A B) := by
  rcases h with ⟨u, v, α, β, rfl, rfl⟩
  induction r with
  | zero =>
    simpa [ofSlices_zero] using (Holor.CPRankMax.zero : Holor.CPRankMax 0 (0 : Holor ℂ [2, m, n]))
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ofSlices_add]
    exact Holor.CPRankMax.succ r _ _
      (cprankMax1_ofSlices_rank1 (α 0) (β 0) (u 0) (v 0))
      (ih (fun t => u t.succ) (fun t => v t.succ) (fun t => α t.succ) (fun t => β t.succ))

private lemma pairRankLe_iff_cprank_le {m n r : ℕ} (T : Holor ℂ [2, m, n]) :
    PairRankLe (slice0 T) (slice1 T) r ↔ T.cprank ≤ r := by
  classical
  constructor
  · intro h
    have hmax : Holor.CPRankMax r T := by
      rw [← ofSlices_slices T]
      exact cprankMax_of_pairRankLe h
    unfold Holor.cprank
    exact Nat.find_min' _ hmax
  · intro hle
    have hspec : Holor.CPRankMax T.cprank T := by
      unfold Holor.cprank
      exact Nat.find_spec (p := fun k => Holor.CPRankMax k T)
        (H := ⟨([2, m, n] : List ℕ).prod, Holor.cprankMax_upper_bound T⟩)
    exact pairRankLe_mono (pairRankLe_of_cprankMax hspec) hle

/-! ### Part 2: Basic closure properties of `PairRankLe` -/

private lemma pairRankLe_transpose {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : PairRankLe A B r) : PairRankLe Aᵀ Bᵀ r := by
  rcases h with ⟨u, v, α, β, hA, hB⟩
  refine ⟨v, u, α, β, ?_, ?_⟩
  · ext i j
    simp [hA, vecMulVec_apply, mul_comm]
  · ext i j
    simp [hB, vecMulVec_apply, mul_comm]

private lemma pairRankLe_slice_combo {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (c₁ c₂ d₁ d₂ : ℂ) (h : PairRankLe A B r) :
    PairRankLe (c₁ • A + c₂ • B) (d₁ • A + d₂ • B) r := by
  rcases h with ⟨u, v, α, β, hA, hB⟩
  refine ⟨u, v, fun t => c₁ * α t + c₂ * β t, fun t => d₁ * α t + d₂ * β t, ?_, ?_⟩
  · ext i j
    simp only [hA, hB, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · ext i j
    simp only [hA, hB, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

private lemma mul_vecMulVec_mul {m m' n n' : ℕ}
    (P : Matrix (Fin m') (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n') ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    P * vecMulVec u v * Q = vecMulVec (P.mulVec u) (Qᵀ.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma pairRankLe_mul {m m' n n' r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (P : Matrix (Fin m') (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n') ℂ)
    (h : PairRankLe A B r) : PairRankLe (P * A * Q) (P * B * Q) r := by
  rcases h with ⟨u, v, α, β, hA, hB⟩
  refine ⟨fun t => P.mulVec (u t), fun t => Qᵀ.mulVec (v t), α, β, ?_, ?_⟩
  · rw [hA, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]
  · rw [hB, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]

private lemma pairRankLe_two_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    PairRankLe A B (2 * m) := by
  have hA : PairRankLe A 0 m := by
    refine ⟨fun i => Pi.single i 1, fun i => A i, fun _ => 1, fun _ => 0, ?_, ?_⟩
    · ext i j
      simp [vecMulVec_apply, Pi.single_apply]
    · ext i j
      simp
  have hB : PairRankLe 0 B m := by
    refine ⟨fun i => Pi.single i 1, fun i => B i, fun _ => 0, fun _ => 1, ?_, ?_⟩
    · ext i j
      simp
    · ext i j
      simp [vecMulVec_apply, Pi.single_apply]
  simpa [two_mul] using pairRankLe_add hA hB

private lemma pairRankLe_diagonal {r : ℕ} (d : Fin r → ℂ) :
    PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) (diagonal d) r := by
  refine ⟨fun t => Pi.single t 1, fun t => Pi.single t 1, fun _ => 1, d, ?_, ?_⟩
  · ext i j
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, one_mul, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · ext i j
    simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-! ### Part 3: Lower Bound (`∃ T : Holor ℂ [2, m, n], m + min m (n / 2) ≤ T.cprank`) -/

/-- Case A (`2 * m ≤ n`): `(I_m | 0 | 0)` and `(0 | I_m | 0)` have rank at least `2 * m`. -/
private lemma lower_bound_caseA {m n : ℕ} (h : 2 * m ≤ n) :
    ∃ A B : Matrix (Fin m) (Fin n) ℂ, ∀ r, PairRankLe A B r → 2 * m ≤ r := by
  let A : Matrix (Fin m) (Fin n) ℂ := fun i j => if i.val = j.val then 1 else 0
  let B : Matrix (Fin m) (Fin n) ℂ := fun i j => if m + i.val = j.val then 1 else 0
  refine ⟨A, B, fun r hr => ?_⟩
  rcases hr with ⟨u, v, α, β, hA, hB⟩
  let V : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range v)
  have hV_le : Module.finrank ℂ V ≤ r := by
    calc Module.finrank ℂ V
        ≤ Fintype.card (Fin r) := finrank_span_le_card (Set.range v) |>.trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
      _ = r := Fintype.card_fin r
  let e : Fin (2 * m) → (Fin n → ℂ) := fun t => Pi.single ⟨t.val, by omega⟩ 1
  have he_mem : ∀ t : Fin (2 * m), e t ∈ V := by
    intro t
    by_cases ht : t.val < m
    · have hrow : A ⟨t.val, ht⟩ = e t := by
        ext j
        simp only [A, e, Pi.single_apply, Fin.ext_iff]
        by_cases heq : j.val = t.val
        · simp [heq]
        · have hne : t.val ≠ j.val := Ne.symm heq
          simp [heq, hne]
      rw [← hrow, hA]
      have hrow_sum : (∑ k : Fin r, α k • vecMulVec (u k) (v k)) ⟨t.val, ht⟩ =
          ∑ k : Fin r, (α k * u k ⟨t.val, ht⟩) • v k := by
        ext j
        simp [vecMulVec_apply, mul_assoc]
      rw [hrow_sum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · have ht2 : t.val - m < m := by omega
      have hrow : B ⟨t.val - m, ht2⟩ = e t := by
        ext j
        simp only [B, e, Pi.single_apply, Fin.ext_iff]
        have hadd : m + (t.val - m) = t.val := by omega
        rw [hadd]
        by_cases heq : j.val = t.val
        · simp [heq]
        · have hne : t.val ≠ j.val := Ne.symm heq
          simp [heq, hne]
      rw [← hrow, hB]
      have hrow_sum : (∑ k : Fin r, β k • vecMulVec (u k) (v k)) ⟨t.val - m, ht2⟩ =
          ∑ k : Fin r, (β k * u k ⟨t.val - m, ht2⟩) • v k := by
        ext j
        simp [vecMulVec_apply, mul_assoc]
      rw [hrow_sum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have he_li : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hval := congrFun hg ⟨t.val, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e,
      Pi.single_apply, Fin.ext_iff] at hval
    have hsum : ∑ i : Fin (2 * m), g i * (if t.val = i.val then (1 : ℂ) else 0) = g t := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        have hne : t.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [← hsum]
    simpa [mul_ite] using hval
  have hle : Submodule.span ℂ (Set.range e) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact he_mem t)
  have hdim_e : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) = 2 * m := by
    rw [finrank_span_eq_card he_li, Fintype.card_fin]
  have hdim_le : 2 * m ≤ Module.finrank ℂ V := by
    rw [← hdim_e]
    exact Submodule.finrank_mono hle
  omega

/-- Key 10-line rank-nullity lower bound: for any `N : Matrix (Fin m) (Fin m) ℂ`,
`PairRankLe 1 N s → m + finrank (range (toLin' N) ⊓ ker (toLin' N)) ≤ s`. -/
private lemma pairRankLe_id_lower_bound {m s : ℕ} (N : Matrix (Fin m) (Fin m) ℂ)
    (h : PairRankLe (1 : Matrix (Fin m) (Fin m) ℂ) N s) :
    m + Module.finrank ℂ (↥(LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N))) ≤ s := by
  classical
  rcases h with ⟨u, v, α, β, hI, hN⟩
  let S₁ : Finset (Fin s) := Finset.univ.filter (fun t => α t ≠ 0)
  let S₀ : Finset (Fin s) := Finset.univ.filter (fun t => α t = 0)
  have hcard : S₁.card + S₀.card = s := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (p := fun t => α t = 0)
    simpa [S₁, S₀, add_comm] using this
  let U₁ : (S₁ → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun w => ∑ t : S₁, w t • (α t.1 • u t.1)
      map_add' := fun x y => by
        ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i; simp [Finset.mul_sum, mul_assoc] }
  let V₁ : (Fin m → ℂ) →ₗ[ℂ] (S₁ → ℂ) :=
    { toFun := fun x t => dotProduct (v t.1) x
      map_add' := fun x y => by ext t; simp [dotProduct_add]
      map_smul' := fun c x => by ext t; simp [dotProduct_smul, smul_eq_mul] }
  let D₁ : (S₁ → ℂ) →ₗ[ℂ] (S₁ → ℂ) :=
    { toFun := fun w t => (β t.1 / α t.1) * w t
      map_add' := fun x y => by ext t; simp [mul_add]
      map_smul' := fun c x => by ext t; simp [smul_eq_mul]; ring }
  let E : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x => ∑ t : S₀, (β t.1 * dotProduct (v t.1) x) • u t.1
      map_add' := fun x y => by
        ext i; simp [dotProduct_add, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
          Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }
  have hUV : ∀ x : Fin m → ℂ, U₁ (V₁ x) = x := by
    intro x
    trans (1 : Matrix (Fin m) (Fin m) ℂ).mulVec x
    · rw [hI]
      ext i
      simp only [U₁, V₁, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
        Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply]
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      have hsplit : ∑ t : Fin s, ∑ j : Fin m, α t * (u t i * v t j) * x j =
          ∑ t ∈ S₁, ∑ j : Fin m, α t * (u t i * v t j) * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        have hα0 : α t = 0 := by
          by_contra hne
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
        simp only [hα0, zero_mul, Finset.sum_const_zero]
      rw [hsplit, ← Finset.sum_attach S₁]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · exact one_mulVec x
  have hN_eq : ∀ x : Fin m → ℂ, toLin' N x = U₁ (D₁ (V₁ x)) + E x := by
    intro x
    ext i
    simp only [toLin'_apply, U₁, D₁, V₁, E, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hN, mulVec, dotProduct,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpart : ∑ t : Fin s, ∑ j : Fin m, β t * (u t i * v t j) * x j =
        (∑ t ∈ S₁, ∑ j : Fin m, β t * (u t i * v t j) * x j) +
        (∑ t ∈ S₀, ∑ j : Fin m, β t * (u t i * v t j) * x j) := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
        (fun t => α t ≠ 0) (fun t => ∑ j : Fin m, β t * (u t i * v t j) * x j)
      simpa [S₁, S₀] using this.symm
    rw [hpart, ← Finset.sum_attach S₁, ← Finset.sum_attach S₀]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hα : α t.1 ≠ 0 := (Finset.mem_filter.mp t.2).2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hα]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hU₁_surj : Function.Surjective U₁ := fun x => ⟨V₁ x, hUV x⟩
  have hV₁_inj : Function.Injective V₁ := Function.LeftInverse.injective hUV
  have hE_rank : Module.finrank ℂ (LinearMap.range E) ≤ S₀.card := by
    let uS₀ : S₀ → (Fin m → ℂ) := fun t => u t.1
    have hle : LinearMap.range E ≤ Submodule.span ℂ (Set.range uS₀) := by
      rintro _ ⟨x, rfl⟩
      change ∑ t : S₀, (β t.1 * dotProduct (v t.1) x) • uS₀ t ∈ Submodule.span ℂ (Set.range uS₀)
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    calc Module.finrank ℂ (LinearMap.range E)
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range uS₀)) := Submodule.finrank_mono hle
      _ ≤ Fintype.card S₀ := (finrank_span_le_card _).trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
      _ = S₀.card := Fintype.card_coe S₀
  let L : Submodule ℂ (Fin m → ℂ) := LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N)
  let H : Submodule ℂ (S₁ → ℂ) := Submodule.comap U₁ (LinearMap.range E)
  have hm_le_s1 : m ≤ S₁.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker U₁
    rw [LinearMap.range_eq_top.mpr hU₁_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  have hH_dim : Module.finrank ℂ H ≤ s - m := by
    let fH : H →ₗ[ℂ] LinearMap.range E :=
      LinearMap.codRestrict (LinearMap.range E) (U₁.domRestrict H) (fun ⟨w, hw⟩ => hw)
    have hfH_surj : Function.Surjective fH := by
      rintro ⟨y, hy⟩
      obtain ⟨w, hw⟩ := hU₁_surj y
      refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
      simpa [H, hw] using hy
    have hfH_ker : Module.finrank ℂ (LinearMap.ker fH) ≤ Module.finrank ℂ (LinearMap.ker U₁) := by
      let g : LinearMap.ker fH →ₗ[ℂ] LinearMap.ker U₁ :=
        { toFun := fun ⟨⟨w, _⟩, hw⟩ => ⟨w, by
            have := congrArg Subtype.val hw
            simpa [fH] using this⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hg_inj : Function.Injective g := by
        rintro ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ heq
        have : w₁ = w₂ := congrArg Subtype.val heq
        subst this; rfl
      exact LinearMap.finrank_le_finrank_of_injective hg_inj
    have hrn := LinearMap.finrank_range_add_finrank_ker fH
    rw [LinearMap.range_eq_top.mpr hfH_surj, finrank_top] at hrn
    have hrnU := LinearMap.finrank_range_add_finrank_ker U₁
    rw [LinearMap.range_eq_top.mpr hU₁_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrnU
    omega
  -- Coordinate projection onto `{t : S₁ | β t = 0}`
  let projZ : (S₁ → ℂ) →ₗ[ℂ] (S₁ → ℂ) :=
    { toFun := fun w t => if β t.1 = 0 then w t else 0
      map_add' := fun x y => by ext t; by_cases h : β t.1 = 0 <;> simp [h]
      map_smul' := fun c x => by ext t; by_cases h : β t.1 = 0 <;> simp [h] }
  have hprojZ_D₁ : ∀ w : S₁ → ℂ, projZ (D₁ w) = 0 := by
    intro w; ext t
    by_cases hβ : β t.1 = 0 <;> simp [projZ, D₁, hβ]
  let φ : L →ₗ[ℂ] (S₁ → ℂ) := (D₁.comp V₁).domRestrict L
  let ψ : H →ₗ[ℂ] (S₁ → ℂ) := projZ.domRestrict H
  have h_range_φ : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ (LinearMap.ker ψ) := by
    let g : LinearMap.range φ →ₗ[ℂ] LinearMap.ker ψ :=
      { toFun := fun ⟨y, hy⟩ =>
          ⟨⟨y, by
            rcases hy with ⟨⟨x, hx⟩, rfl⟩
            have hNx : toLin' N x = 0 := hx.2
            have hEq := hN_eq x
            rw [hNx] at hEq
            have hU : U₁ (D₁ (V₁ x)) = E (-x) := by
              rw [map_neg]
              exact eq_neg_of_add_eq_zero_left hEq.symm
            exact ⟨-x, hU.symm⟩⟩, by
            rcases hy with ⟨⟨x, _⟩, rfl⟩
            exact hprojZ_D₁ (V₁ x)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg_inj : Function.Injective g := by
      rintro ⟨y₁, _⟩ ⟨y₂, _⟩ heq
      exact Subtype.ext (congrArg (fun z => z.1.1) heq)
    exact LinearMap.finrank_le_finrank_of_injective hg_inj
  have h_ker_φ : Module.finrank ℂ (LinearMap.ker φ) ≤ Module.finrank ℂ (LinearMap.range ψ) := by
    let g : LinearMap.ker φ →ₗ[ℂ] LinearMap.range ψ :=
      { toFun := fun ⟨⟨x, hx⟩, hφx⟩ =>
          ⟨V₁ x, by
            rcases hx.1 with ⟨y, hy⟩
            have hD0 : D₁ (V₁ x) = 0 := hφx
            have hproj_eq : projZ (V₁ x) = V₁ x := by
              ext t
              by_cases hβ : β t.1 = 0
              · simp [projZ, hβ]
              · have hα : α t.1 ≠ 0 := (Finset.mem_filter.mp t.2).2
                have h0 : (β t.1 / α t.1) * V₁ x t = 0 := congrFun hD0 t
                have hfrac : β t.1 / α t.1 ≠ 0 := div_ne_zero hβ hα
                have hVx0 : V₁ x t = 0 := (mul_eq_zero.mp h0).resolve_left hfrac
                simp [projZ, hβ, hVx0]
            have hmemH : V₁ x - D₁ (V₁ y) ∈ H := by
              change U₁ (V₁ x - D₁ (V₁ y)) ∈ LinearMap.range E
              rw [map_sub, hUV x]
              have hNy : U₁ (D₁ (V₁ y)) + E y = x := by rw [← hN_eq y, hy]
              have hsub : x - U₁ (D₁ (V₁ y)) = E y := by rw [← hNy]; abel
              rw [hsub]
              exact ⟨y, rfl⟩
            refine ⟨⟨V₁ x - D₁ (V₁ y), hmemH⟩, ?_⟩
            change projZ (V₁ x - D₁ (V₁ y)) = V₁ x
            rw [map_sub, hproj_eq, hprojZ_D₁, sub_zero]⟩
        map_add' := fun ⟨⟨x₁, _⟩, _⟩ ⟨⟨x₂, _⟩, _⟩ => Subtype.ext (map_add V₁ x₁ x₂)
        map_smul' := fun c ⟨⟨x, _⟩, _⟩ => Subtype.ext (map_smul V₁ c x) }
    have hg_inj : Function.Injective g := by
      rintro ⟨⟨x₁, _⟩, _⟩ ⟨⟨x₂, _⟩, _⟩ heq
      have hVeq : V₁ x₁ = V₁ x₂ := congrArg Subtype.val heq
      exact Subtype.ext (Subtype.ext (hV₁_inj hVeq))
    exact LinearMap.finrank_le_finrank_of_injective hg_inj
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  change m + Module.finrank ℂ L ≤ s
  omega

/-- Extract a basis-sized linearly independent subset of indices from a spanning family. -/
private lemma exists_finset_basis_of_span_top {r a : ℕ} (w : Fin r → (Fin a → ℂ))
    (hspan : Submodule.span ℂ (Set.range w) = ⊤) :
    ∃ (S : Finset (Fin r)), S.card = a ∧ LinearIndependent ℂ (fun t : S => w t.1) := by
  classical
  -- Induct on a maximal linearly independent finset `S : Finset (Fin r)`
  have hex_max : ∃ S : Finset (Fin r), LinearIndependent ℂ (fun t : S => w t.1) ∧
      ∀ t : Fin r, w t ∈ Submodule.span ℂ (Set.range (fun s : S => w s.1)) := by
    let P : ℕ → Prop := fun k => ∃ S : Finset (Fin r), S.card = k ∧
      LinearIndependent ℂ (fun t : S => w t.1)
    have hP0 : P 0 := ⟨∅, rfl, by
      rw [Fintype.linearIndependent_iff]
      intro g _ t; exact False.elim (Finset.notMem_empty t.1 t.2)⟩
    have hP_bdd : ∀ k, P k → k ≤ r := by
      rintro k ⟨S, rfl, _⟩
      exact (Finset.card_le_univ S).trans (by simp)
    -- Take maximal k with P k
    let S_ks : Finset ℕ := (Finset.range (r + 1)).filter P
    have hne : S_ks.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
    let kmax := S_ks.max' hne
    have hkmax_mem : kmax ∈ S_ks := Finset.max'_mem S_ks hne
    obtain ⟨S, hScard, hSli⟩ := (Finset.mem_filter.mp hkmax_mem).2
    refine ⟨S, hSli, fun t => ?_⟩
    by_contra hnot
    have ht_notS : t ∉ S := fun ht => hnot (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    let S' : Finset (Fin r) := insert t S
    have hS'_card : S'.card = kmax + 1 := by
      rw [Finset.card_insert_of_notMem ht_notS, hScard]
    have hS'_li : LinearIndependent ℂ (fun s : S' => w s.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgt0 : g ⟨t, Finset.mem_insert_self t S⟩ = 0 := by
        by_contra hne0
        have hsum_split : g ⟨t, Finset.mem_insert_self t S⟩ • w t +
            ∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1 = 0 := by
          have h1 : ∑ s : S', g s • w s.1 = ∑ s ∈ S'.attach, g s • w s.1 := rfl
          rw [← hg, h1]
          have hins : S'.attach = insert ⟨t, Finset.mem_insert_self t S⟩
              (S.attach.map ⟨fun s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩,
                fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_iff,
              Subtype.mk.injEq]
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · left; rfl
            · right; exact ⟨⟨x, hxS⟩, trivial, rfl⟩
          rw [hins, Finset.sum_insert, Finset.sum_map]
          · rfl
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨⟨x, hxS⟩, _, hx⟩
            have hxt : x = t := congrArg Subtype.val hx
            exact ht_notS (hxt ▸ hxS)
        have hwt : w t = -(g ⟨t, Finset.mem_insert_self t S⟩)⁻¹ •
            ∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1 := by
          have h2 : g ⟨t, Finset.mem_insert_self t S⟩ • w t =
              -∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1 :=
            eq_neg_of_add_eq_zero_left hsum_split
          calc w t = (g ⟨t, Finset.mem_insert_self t S⟩)⁻¹ •
                (g ⟨t, Finset.mem_insert_self t S⟩ • w t) := by rw [inv_smul_smul₀ hne0]
            _ = (g ⟨t, Finset.mem_insert_self t S⟩)⁻¹ •
                (-∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1) := by rw [h2]
            _ = _ := by rw [smul_neg, neg_smul]
        apply hnot
        rw [hwt]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
      have hsumS : ∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1 = 0 := by
        have hsum_split : g ⟨t, Finset.mem_insert_self t S⟩ • w t +
            ∑ s : S, g ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • w s.1 = 0 := by
          have h1 : ∑ s : S', g s • w s.1 = ∑ s ∈ S'.attach, g s • w s.1 := rfl
          rw [← hg, h1]
          have hins : S'.attach = insert ⟨t, Finset.mem_insert_self t S⟩
              (S.attach.map ⟨fun s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩,
                fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_iff,
              Subtype.mk.injEq]
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · left; rfl
            · right; exact ⟨⟨x, hxS⟩, trivial, rfl⟩
          rw [hins, Finset.sum_insert, Finset.sum_map]
          · rfl
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨⟨x, hxS⟩, _, hx⟩
            have hxt : x = t := congrArg Subtype.val hx
            exact ht_notS (hxt ▸ hxS)
        simpa [hgt0] using hsum_split
      intro s
      rcases Finset.mem_insert.mp s.2 with hst | hsS
      · have : s = ⟨t, Finset.mem_insert_self t S⟩ := Subtype.ext hst
        rw [this]; exact hgt0
      · have := Fintype.linearIndependent_iff.mp hSli
          (fun x : S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hsumS ⟨s.1, hsS⟩
        exact this
    have hPsucc : P (kmax + 1) := ⟨S', hS'_card, hS'_li⟩
    have hle_r : kmax + 1 ≤ r := hP_bdd _ hPsucc
    have hmem : kmax + 1 ∈ S_ks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPsucc⟩
    have := Finset.le_max' S_ks (kmax + 1) hmem
    omega
  obtain ⟨S, hSli, hSspan⟩ := hex_max
  have htop : Submodule.span ℂ (Set.range (fun s : S => w s.1)) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hSspan t)
  have hcard : S.card = a := by
    have h1 := finrank_span_eq_card hSli
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  exact ⟨S, hcard, hSli⟩

/-- Case B (`m ≤ n < 2 * m`): block-diagonal `L₁^a ⊕ J₂(0)^b ⊕ J₁(0)^c` achieves rank `≥ m + ⌊n/2⌋`. -/
private lemma lower_bound_caseB {m n : ℕ} (hmn : m ≤ n) (hn : n < 2 * m) :
    ∃ A B : Matrix (Fin m) (Fin n) ℂ, ∀ r, PairRankLe A B r → m + n / 2 ≤ r := by
  classical
  let k := n / 2
  have hk_lt : k < m := by omega
  let a := if m ≤ 2 * k then 2 * k - m else 0
  let b := if m ≤ 2 * k then m - k else k
  have hab : a + b = k := by simp only [a, b]; split_ifs <;> omega
  have habm : a + 2 * b ≤ m := by simp only [a, b]; split_ifs <;> omega
  have hma_le_n : m + a ≤ n := by simp only [a]; split_ifs <;> omega
  -- Define A = (I_m | 0) and B = (0_a ⊕ J₂(0)^b ⊕ 0_c | (I_a; 0) | 0)
  let A : Matrix (Fin m) (Fin n) ℂ := fun i j => if i.val = j.val then 1 else 0
  let B : Matrix (Fin m) (Fin n) ℂ := fun i j =>
    if i.val < a then (if m + i.val = j.val then 1 else 0)
    else if ∃ t : Fin b, i.val = a + 2 * t.val ∧ j.val = a + 2 * t.val + 1 then 1
    else 0
  refine ⟨A, B, fun r hr => ?_⟩
  rcases hr with ⟨u, v, α, β, hA, hB⟩
  -- Project onto columns `m .. m + a - 1`
  let π₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin a → ℂ) :=
    { toFun := fun w p => w ⟨m + p.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Every standard basis vector `Pi.single p 1` in `Fin a → ℂ` is in `span (range (π₂ ∘ v))`
  have hspan_top : Submodule.span ℂ (Set.range (fun t : Fin r => π₂ (v t))) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ p : Fin a, w p • Pi.single p (1 : ℂ) := by
      ext q; simp [Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    have hrow : π₂ (B ⟨p.val, by omega⟩) = Pi.single p 1 := by
      ext q
      simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, B, p.isLt, ↓reduceIte, Pi.single_apply,
        Fin.ext_iff]
      by_cases hpq : q.val = p.val
      · simp [hpq]
      · have hne : p.val ≠ q.val := Ne.symm hpq
        simp [hpq, hne]
    rw [← hrow, hB]
    have hrow_sum : π₂ ((∑ t : Fin r, β t • vecMulVec (u t) (v t)) ⟨p.val, by omega⟩) =
        ∑ t : Fin r, (β t * u t ⟨p.val, by omega⟩) • π₂ (v t) := by
      ext q
      simp [π₂, vecMulVec_apply, mul_assoc]
    rw [hrow_sum]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  -- Pick `a` indices whose `π₂ (v t)` form a basis of `Fin a → ℂ`
  obtain ⟨S, hS_card, hS_li⟩ := exists_finset_basis_of_span_top (fun t : Fin r => π₂ (v t)) hspan_top
  have ha_le_r : a ≤ r := by
    rw [← hS_card]
    exact (Finset.card_le_univ S).trans (by simp)
  let eS : Fin a ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let ι : Fin a → Fin r := fun p => (eS p).1
  have hι_li : LinearIndependent ℂ (fun p : Fin a => π₂ (v (ι p))) :=
    hS_li.comp eS eS.injective
  let T : Matrix (Fin a) (Fin a) ℂ := fun p q => π₂ (v (ι p)) q
  have hT_unit : IsUnit T.det := by
    have hT_li : LinearIndependent ℂ (fun p : Fin a => T p) := hι_li
    have hker : LinearMap.ker (toLin' Tᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hsum : ∑ p : Fin a, c p • T p = 0 := by
        ext q
        have hq := congrFun hc q
        simp only [toLin'_apply, mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hq
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hq]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      ext p
      exact Fintype.linearIndependent_iff.mp hT_li c hsum p
    have hdetT : Tᵀ.det ≠ 0 := by
      intro h0
      obtain ⟨c, hc0, hTc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hc0 (by
        have : c ∈ LinearMap.ker (toLin' Tᵀ) := hTc
        rw [hker] at this; exact this)
    rw [det_transpose] at hdetT
    exact isUnit_iff_ne_zero.mpr hdetT
  let V₁ : Matrix (Fin a) (Fin m) ℂ := fun p l => v (ι p) ⟨l.val, by omega⟩
  let R : Matrix (Fin a) (Fin m) ℂ := -(T⁻¹ * V₁)
  let Q : Matrix (Fin n) (Fin m) ℂ := fun j l =>
    if hjm : j.val < m then (if j.val = l.val then 1 else 0)
    else if hja : j.val < m + a then R ⟨j.val - m, by omega⟩ l
    else 0
  have hAQ : A * Q = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [A, Q, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin n)]
    · simp [i.isLt, Fin.ext_iff]
    · intro j _ hj
      have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_kill : ∀ p : Fin a, Qᵀ.mulVec (v (ι p)) = 0 := by
    intro p
    ext l
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin n, Q j l * v (ι p) j =
        v (ι p) ⟨l.val, by omega⟩ + ∑ q : Fin a, R q l * v (ι p) ⟨m + q.val, by omega⟩ := by
      have h1 : ∑ j : Fin n, Q j l * v (ι p) j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), Q j l * v (ι p) j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < m), Q j l * v (ι p) j) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      congr 1
      · rw [Finset.sum_eq_single (⟨l.val, by omega⟩ : Fin n)]
        · simp [Q, l.isLt]
        · intro j hj hne
          have hjm : j.val < m := (Finset.mem_filter.mp hj).2
          have hval : j.val ≠ l.val := fun h => hne (Fin.ext h)
          simp [Q, hjm, hval]
        · intro hl
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨l.val, by omega⟩ : Fin n), l.isLt⟩) hl
      · let f : Fin a → Fin n := fun q => ⟨m + q.val, by omega⟩
        have hf_inj : Function.Injective f := fun q₁ q₂ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; omega)
        have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun j : Fin n => ¬ j.val < m) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨q, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun q₁ _ q₂ _ h => hf_inj h)]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h1' : ¬ (f q).val < m := by dsimp [f]; omega
          have h2' : (f q).val < m + a := by dsimp [f]; omega
          simp [Q, h1', h2', f]
        · intro j hj hnot
          have hjm : ¬ j.val < m := (Finset.mem_filter.mp hj).2
          have hja : ¬ j.val < m + a := by
            intro hlt
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨j.val - m, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [f]; omega)⟩
          simp [Q, hjm, hja]
    rw [hsum]
    have hTR : (T * R) p l = -V₁ p l := by
      have : T * R = -V₁ := by
        dsimp only [R]
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv T hT_unit, Matrix.one_mul]
      rw [this, Matrix.neg_apply]
    have hTR_expand : (T * R) p l = ∑ q : Fin a, R q l * v (ι p) ⟨m + q.val, by omega⟩ := by
      rw [Matrix.mul_apply]
      simp only [T, π₂, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [← hTR_expand, hTR]
    simp [V₁]
  have hBQ_rank : PairRankLe (1 : Matrix (Fin m) (Fin m) ℂ) (B * Q) (r - a) := by
    let Sc : Finset (Fin r) := Finset.univ \ S
    have hSc_card : Sc.card = r - a := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
    let eSc : Fin (r - a) ≃ Sc := (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
    refine ⟨fun t => u (eSc t).1, fun t => Qᵀ.mulVec (v (eSc t).1),
      fun t => α (eSc t).1, fun t => β (eSc t).1, ?_, ?_⟩
    · rw [← hAQ]
      ext i l
      have hAQ_sum : A * Q = ∑ t : Fin r, α t • vecMulVec (u t) (Qᵀ.mulVec (v t)) := by
        rw [hA, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.smul_mul, ← Matrix.one_mul (vecMulVec (u t) (v t)), mul_vecMulVec_mul,
          one_mulVec]
      rw [hAQ_sum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      have hzero : ∀ t ∈ S, α t * (u t i * Qᵀ.mulVec (v t) l) = 0 := by
        intro t ht
        have hkill : Qᵀ.mulVec (v t) = 0 := by
          have := hQ_kill (eS.symm ⟨t, ht⟩)
          simpa [ι] using this
        simp [hkill]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS0 : ∑ t ∈ S, α t * (u t i * Qᵀ.mulVec (v t) l) = 0 :=
        Finset.sum_eq_zero hzero
      rw [hS0, add_zero]
      rw [← Finset.sum_attach Sc]
      exact (Fintype.sum_equiv eSc _ _ (fun _ => rfl)).symm
    · ext i l
      have hBQ_sum : B * Q = ∑ t : Fin r, β t • vecMulVec (u t) (Qᵀ.mulVec (v t)) := by
        rw [hB, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.smul_mul, ← Matrix.one_mul (vecMulVec (u t) (v t)), mul_vecMulVec_mul,
          one_mulVec]
      rw [hBQ_sum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      have hzero : ∀ t ∈ S, β t * (u t i * Qᵀ.mulVec (v t) l) = 0 := by
        intro t ht
        have hkill : Qᵀ.mulVec (v t) = 0 := by
          have := hQ_kill (eS.symm ⟨t, ht⟩)
          simpa [ι] using this
        simp [hkill]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS0 : ∑ t ∈ S, β t * (u t i * Qᵀ.mulVec (v t) l) = 0 :=
        Finset.sum_eq_zero hzero
      rw [hS0, add_zero]
      rw [← Finset.sum_attach Sc]
      exact (Fintype.sum_equiv eSc _ _ (fun _ => rfl)).symm
  let N : Matrix (Fin m) (Fin m) ℂ := (B * Q)ᵀ
  have hN_rank : PairRankLe (1 : Matrix (Fin m) (Fin m) ℂ) N (r - a) := by
    simpa [N, transpose_one] using pairRankLe_transpose hBQ_rank
  have hlb := pairRankLe_id_lower_bound N hN_rank
  let w : Fin b → (Fin m → ℂ) := fun t => Pi.single ⟨a + 2 * t.val + 1, by omega⟩ 1
  have hw_mem : ∀ t : Fin b, w t ∈ LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N) := by
    intro t
    have hBQ_row : ∀ i : Fin m, a ≤ i.val → ∀ l : Fin m, (B * Q) i l = B i ⟨l.val, by omega⟩ := by
      intro i hi l
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨l.val, by omega⟩ : Fin n)]
      · simp [Q, l.isLt]
      · intro j _ hj
        by_cases hjm : j.val < m
        · have hne : j.val ≠ l.val := fun h => hj (Fin.ext h)
          simp [Q, hjm, hne]
        · have hBi : B i j = 0 := by
            have hnot1 : ¬ i.val < a := by omega
            have hnot2 : ¬ ∃ t' : Fin b, i.val = a + 2 * t'.val ∧ j.val = a + 2 * t'.val + 1 := by
              rintro ⟨t', _, hj'⟩; omega
            simp [B, hnot1, hnot2]
          simp [hBi]
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · refine ⟨Pi.single ⟨a + 2 * t.val, by omega⟩ 1, ?_⟩
      ext l
      simp only [toLin'_apply, mulVec, dotProduct, N, transpose_apply, w, Pi.single_apply]
      rw [Finset.sum_eq_single (⟨a + 2 * t.val, by omega⟩ : Fin m)]
      · simp only [↓reduceIte, mul_one]
        rw [hBQ_row ⟨a + 2 * t.val, by omega⟩ (by dsimp; omega) l]
        simp only [B, show ¬ (a + 2 * t.val < a) by omega, ↓reduceIte, Fin.ext_iff]
        by_cases hl : l.val = a + 2 * t.val + 1
        · simp [hl]
        · simp only [hl, ↓reduceIte]
          split_ifs with hex
          · rcases hex with ⟨t', ht', hl'⟩
            have : t' = t := Fin.ext (by omega)
            subst this; exact absurd hl' hl
          · rfl
      · intro i _ hi
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change toLin' N (w t) = 0
      ext l
      simp only [toLin'_apply, mulVec, dotProduct, N, transpose_apply, w, Pi.single_apply,
        Pi.zero_apply]
      rw [Finset.sum_eq_single (⟨a + 2 * t.val + 1, by omega⟩ : Fin m)]
      · simp only [↓reduceIte, mul_one]
        rw [hBQ_row ⟨a + 2 * t.val + 1, by omega⟩ (by dsimp; omega) l]
        have hnot1 : ¬ (a + 2 * t.val + 1 < a) := by omega
        have hnot2 : ¬ ∃ t' : Fin b, a + 2 * t.val + 1 = a + 2 * t'.val ∧ l.val = a + 2 * t'.val + 1 := by
          rintro ⟨t', ht', _⟩; omega
        simp [B, hnot1, hnot2]
      · intro i _ hi
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hw_li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hval := congrFun hg ⟨a + 2 * t.val + 1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w,
      Pi.single_apply, Fin.ext_iff] at hval
    have hsum : ∑ i : Fin b, g i * (if a + 2 * t.val + 1 = a + 2 * i.val + 1 then (1 : ℂ) else 0) = g t := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        have hne : t.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    simpa [mul_ite] using hval
  have hb_le : b ≤ Module.finrank ℂ (↥(LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N))) := by
    have hle : Submodule.span ℂ (Set.range w) ≤
        LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N) :=
      Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hw_mem t)
    calc b = Fintype.card (Fin b) := (Fintype.card_fin b).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := (finrank_span_eq_card hw_li).symm
      _ ≤ Module.finrank ℂ (↥(LinearMap.range (toLin' N) ⊓ LinearMap.ker (toLin' N))) :=
          Submodule.finrank_mono hle
  omega

/-- Combined lower bound for `2 ≤ m ≤ n`. -/
private lemma lower_bound_exists {m n : ℕ} (hmn : m ≤ n) :
    ∃ T : Holor ℂ [2, m, n], m + min m (n / 2) ≤ T.cprank := by
  by_cases h2m : 2 * m ≤ n
  · obtain ⟨A, B, hAB⟩ := lower_bound_caseA h2m
    refine ⟨ofSlices A B, ?_⟩
    have hmin : m + min m (n / 2) = 2 * m := by omega
    rw [hmin]
    have hpr : PairRankLe A B (ofSlices A B).cprank := by
      have := (pairRankLe_iff_cprank_le (ofSlices A B)).mpr le_rfl
      rwa [slice0_ofSlices, slice1_ofSlices] at this
    exact hAB _ hpr
  · obtain ⟨A, B, hAB⟩ := lower_bound_caseB hmn (by omega)
    refine ⟨ofSlices A B, ?_⟩
    have hmin : m + min m (n / 2) = m + n / 2 := by omega
    rw [hmin]
    have hpr : PairRankLe A B (ofSlices A B).cprank := by
      have := (pairRankLe_iff_cprank_le (ofSlices A B)).mpr le_rfl
      rwa [slice0_ofSlices, slice1_ofSlices] at this
    exact hAB _ hpr

/-! ### Part 4: Upper Bound — Square Case (`PairRankLe 1 M (r + r / 2)`) -/

private lemma pairRankLe_of_similar {r s : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (P : Matrix (Fin r) (Fin r) ℂ) (hP : IsUnit P.det)
    (h : PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) (P⁻¹ * M * P) s) :
    PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) M s := by
  have h1 := pairRankLe_mul P P⁻¹ h
  have hI : P * (1 : Matrix (Fin r) (Fin r) ℂ) * P⁻¹ = 1 := by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
  have hM : P * (P⁻¹ * M * P) * P⁻¹ = M := by
    calc P * (P⁻¹ * M * P) * P⁻¹
        = (P * P⁻¹) * M * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [Matrix.mul_nonsing_inv P hP]
      _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
  rwa [hI, hM] at h1

private lemma pairRankLe_id_of_shift {r s : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (c : ℂ)
    (h : PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) (M - c • 1) s) :
    PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) M s := by
  have h1 := pairRankLe_slice_combo 1 0 c 1 h
  have hA : (1 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) + (0 : ℂ) • (M - c • 1) = 1 := by
    simp
  have hB : c • (1 : Matrix (Fin r) (Fin r) ℂ) + (1 : ℂ) • (M - c • 1) = M := by
    simp [add_sub_cancel]
  rwa [hA, hB] at h1

/-- If `M` decomposes along a direct sum `U ⊕ V = ℂ^r` of `M`-invariant subspaces,
then `PairRankLe 1 M (s₁ + s₂)` follows from bounds on the two invariant blocks. -/
private lemma pairRankLe_id_of_direct_sum {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ)
    (U V : Submodule ℂ (Fin r → ℂ))
    (hdisj : U ⊓ V = ⊥) (hsup : U ⊔ V = ⊤)
    (hUinv : ∀ x ∈ U, M.mulVec x ∈ U) (hVinv : ∀ x ∈ V, M.mulVec x ∈ V) :
    ∃ (M₁ : Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ)
      (M₂ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ),
      (∀ (x : Fin (Module.finrank ℂ U) → ℂ),
        M.mulVec (∑ i, x i • ((Module.finBasis ℂ U i : U) : Fin r → ℂ)) =
        ∑ i, (M₁.mulVec x) i • ((Module.finBasis ℂ U i : U) : Fin r → ℂ)) ∧
      (∀ (s₁ s₂ : ℕ), PairRankLe 1 M₁ s₁ → PairRankLe 1 M₂ s₂ →
        PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) M (s₁ + s₂)) := by
  let r₁ := Module.finrank ℂ U
  let r₂ := Module.finrank ℂ V
  let bU : Module.Basis (Fin r₁) ℂ U := Module.finBasis ℂ U
  let bV : Module.Basis (Fin r₂) ℂ V := Module.finBasis ℂ V
  have hr_eq : r₁ + r₂ = r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin (r₁ + r₂) ≃ Fin r := finCongr hr_eq
  -- Restrict `toLin' M` to `U` and `V`
  let fU : U →ₗ[ℂ] U :=
    LinearMap.codRestrict U ((toLin' M).domRestrict U) (fun ⟨x, hx⟩ => hUinv x hx)
  let fV : V →ₗ[ℂ] V :=
    LinearMap.codRestrict V ((toLin' M).domRestrict V) (fun ⟨x, hx⟩ => hVinv x hx)
  let M₁ : Matrix (Fin r₁) (Fin r₁) ℂ := LinearMap.toMatrix bU bU fU
  let M₂ : Matrix (Fin r₂) (Fin r₂) ℂ := LinearMap.toMatrix bV bV fV
  -- Columns of `P` are `bU` followed by `bV`, indexed by `Fin r` via `e.symm`
  let P : Matrix (Fin r) (Fin r) ℂ := fun i j =>
    Fin.addCases (motive := fun _ => Fin r → ℂ)
      (fun a => (bU a : Fin r → ℂ)) (fun b => (bV b : Fin r → ℂ)) (e.symm j) i
  have hP_unit : IsUnit P.det := by
    have hker : LinearMap.ker (toLin' P) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      let cU : Fin r₁ → ℂ := fun a => c (e (Fin.castAdd r₂ a))
      let cV : Fin r₂ → ℂ := fun b => c (e (Fin.natAdd r₁ b))
      let xU : U := ∑ a : Fin r₁, cU a • bU a
      let xV : V := ∑ b : Fin r₂, cV b • bV b
      have hsum : (xU : Fin r → ℂ) + (xV : Fin r → ℂ) = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [toLin'_apply, mulVec, dotProduct, Pi.zero_apply] at hi
        have hreidx : ∑ j : Fin r, P i j * c j =
            ∑ k : Fin (r₁ + r₂), P i (e k) * c (e k) :=
          (Fintype.sum_equiv e (fun k => P i (e k) * c (e k)) (fun j => P i j * c j)
            (fun _ => rfl)).symm
        rw [hreidx, Fin.sum_univ_add] at hi
        simp only [P, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right] at hi
        simp only [Pi.add_apply, Pi.zero_apply, xU, xV, Submodule.coe_sum,
          SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hi]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        · refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      have hxU_mem : (xU : Fin r → ℂ) ∈ U ⊓ V := by
        refine ⟨xU.2, ?_⟩
        have : (xU : Fin r → ℂ) = -(xV : Fin r → ℂ) := eq_neg_of_add_eq_zero_left hsum
        rw [this]
        exact V.neg_mem xV.2
      rw [hdisj] at hxU_mem
      have hxU0 : xU = 0 := Subtype.ext hxU_mem
      have hxV0 : xV = 0 := Subtype.ext (by
        have : (xV : Fin r → ℂ) = -(xU : Fin r → ℂ) := eq_neg_of_add_eq_zero_right hsum
        simpa [hxU0] using this)
      have hcU0 : ∀ a, cU a = 0 := fun a => Fintype.linearIndependent_iff.mp bU.linearIndependent cU hxU0 a
      have hcV0 : ∀ b, cV b = 0 := fun b => Fintype.linearIndependent_iff.mp bV.linearIndependent cV hxV0 b
      ext j
      have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
      rw [hj]
      refine Fin.addCases (fun a => hcU0 a) (fun b => hcV0 b) (e.symm j)
    have hdet : P.det ≠ 0 := by
      intro h0
      obtain ⟨c, hc0, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hc0 (by
        have : c ∈ LinearMap.ker (toLin' P) := hPc
        rw [hker] at this; exact this)
    exact isUnit_iff_ne_zero.mpr hdet
  -- Inclusion/projection matrices `E₁ : r × r₁`, `F₁ : r₁ × r`, `E₂ : r × r₂`, `F₂ : r₂ × r`
  let E₁ : Matrix (Fin r) (Fin r₁) ℂ := fun i a => P i (e (Fin.castAdd r₂ a))
  let E₂ : Matrix (Fin r) (Fin r₂) ℂ := fun i b => P i (e (Fin.natAdd r₁ b))
  let F₁ : Matrix (Fin r₁) (Fin r) ℂ := fun a j => P⁻¹ (e (Fin.castAdd r₂ a)) j
  let F₂ : Matrix (Fin r₂) (Fin r) ℂ := fun b j => P⁻¹ (e (Fin.natAdd r₁ b)) j
  have hEF_id : E₁ * F₁ + E₂ * F₂ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [E₁, E₂, F₁, F₂]
    rw [← Fin.sum_univ_add (f := fun k : Fin (r₁ + r₂) => P i (e k) * P⁻¹ (e k) j)]
    have hsum : ∑ k : Fin (r₁ + r₂), P i (e k) * P⁻¹ (e k) j = ∑ t : Fin r, P i t * P⁻¹ t j :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv P hP_unit]
  have hME₁ : M * E₁ = E₁ * M₁ := by
    ext i a
    have h1 : M.mulVec (bU a : Fin r → ℂ) = (fU (bU a) : Fin r → ℂ) := rfl
    have h2 : fU (bU a) = ∑ a' : Fin r₁, M₁ a' a • bU a' := by
      have := bU.sum_repr (fU (bU a))
      rw [← this]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp [M₁, LinearMap.toMatrix_apply]
    have h3 : (M * E₁) i a = (M.mulVec (bU a : Fin r → ℂ)) i := by
      rw [Matrix.mul_apply]
      simp [mulVec, dotProduct, E₁, P]
    rw [h3, h1, h2, Matrix.mul_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, E₁, P, Equiv.symm_apply_apply,
      Fin.addCases_left]
    refine Finset.sum_congr rfl fun a' _ => mul_comm _ _
  have hME₂ : M * E₂ = E₂ * M₂ := by
    ext i b
    have h1 : M.mulVec (bV b : Fin r → ℂ) = (fV (bV b) : Fin r → ℂ) := rfl
    have h2 : fV (bV b) = ∑ b' : Fin r₂, M₂ b' b • bV b' := by
      have := bV.sum_repr (fV (bV b))
      rw [← this]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp [M₂, LinearMap.toMatrix_apply]
    have h3 : (M * E₂) i b = (M.mulVec (bV b : Fin r → ℂ)) i := by
      rw [Matrix.mul_apply]
      simp [mulVec, dotProduct, E₂, P]
    rw [h3, h1, h2, Matrix.mul_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, E₂, P, Equiv.symm_apply_apply,
      Fin.addCases_right]
    refine Finset.sum_congr rfl fun b' _ => mul_comm _ _
  refine ⟨M₁, M₂, ?_, fun s₁ s₂ h₁ h₂ => ?_⟩
  · intro x
    have hsum : ∑ a : Fin r₁, x a • ((bU a : U) : Fin r → ℂ) = E₁.mulVec x := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, E₁, P,
        Equiv.symm_apply_apply, Fin.addCases_left]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hsum2 : ∑ a : Fin r₁, (M₁.mulVec x) a • ((bU a : U) : Fin r → ℂ) = E₁.mulVec (M₁.mulVec x) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, E₁, P,
        Equiv.symm_apply_apply, Fin.addCases_left]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsum, hsum2, Matrix.mulVec_mulVec, hME₁, ← Matrix.mulVec_mulVec]
  · have hp₁ := pairRankLe_mul E₁ F₁ h₁
    have hp₂ := pairRankLe_mul E₂ F₂ h₂
    have hsum := pairRankLe_add hp₁ hp₂
    have hA : E₁ * (1 : Matrix (Fin r₁) (Fin r₁) ℂ) * F₁ +
        E₂ * (1 : Matrix (Fin r₂) (Fin r₂) ℂ) * F₂ = 1 := by
      simpa [Matrix.mul_one] using hEF_id
    have hB : E₁ * M₁ * F₁ + E₂ * M₂ * F₂ = M := by
      rw [← hME₁, ← hME₂, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hEF_id,
        Matrix.mul_one]
    rwa [hA, hB] at hsum

/-- Lower-shift Jordan nilpotent block of size `k`. -/
private def jordanNilp (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

/-- Cyclic shift matrix of size `k`. -/
private def cyclicShift (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => if i.val = (j.val + 1) % k then 1 else 0

/-- Any cyclic shift matrix of size `k ≥ 1` is diagonalizable over `ℂ`, so `PairRankLe 1 (cyclicShift k) k`. -/
private lemma pairRankLe_cyclicShift {k : ℕ} (hk : 1 ≤ k) :
    PairRankLe (1 : Matrix (Fin k) (Fin k) ℂ) (cyclicShift k) k := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  let ω : Fin k → ℂ := fun t => ζ ^ t.val
  have hζ_pow : ζ ^ k = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hk0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_pow : ∀ t : Fin k, (ω t) ^ k = 1 := by
    intro t
    dsimp only [ω]
    rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
  have hω_ne0 : ∀ t : Fin k, ω t ≠ 0 := fun t => by
    dsimp only [ω, ζ]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have hω_inj : Function.Injective ω := by
    intro a b hab
    have hratio : Complex.exp ((↑(a.val : ℤ) - ↑(b.val : ℤ)) * (2 * Real.pi * Complex.I / (k : ℂ))) = 1 := by
      have ha : ω a = Complex.exp ((a.val : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ))) := by
        dsimp only [ω, ζ]; rw [← Complex.exp_nat_mul]
      have hb : ω b = Complex.exp ((b.val : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ))) := by
        dsimp only [ω, ζ]; rw [← Complex.exp_nat_mul]
      rw [sub_mul, Complex.exp_sub]
      simp only [Int.cast_natCast]
      rw [← ha, ← hb, hab, div_self (hω_ne0 b)]
    rw [Complex.exp_eq_one_iff] at hratio
    rcases hratio with ⟨n, hn⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ) = (n : ℂ) := by
      have h1 : (((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        convert hn using 1
        simp only [Int.cast_natCast]; ring
      exact mul_right_cancel₀ h2piI h1
    have hmul : (a.val : ℂ) - (b.val : ℂ) = (n : ℂ) * (k : ℂ) := by
      rw [← hdiv]; field_simp [hk0]
    have hint : (a.val : ℤ) - (b.val : ℤ) = n * (k : ℤ) := by
      exact_mod_cast hmul
    have hbounds : -(k : ℤ) < (a.val : ℤ) - (b.val : ℤ) ∧ (a.val : ℤ) - (b.val : ℤ) < (k : ℤ) := by
      have ha' := a.isLt
      have hb' := b.isLt
      omega
    have hn0 : n = 0 := by nlinarith
    have hab_val : a.val = b.val := by
      have : (a.val : ℤ) - (b.val : ℤ) = 0 := by rw [hint, hn0, zero_mul]
      omega
    exact Fin.ext hab_val
  -- Vandermonde transpose `V i t = (ω t) ^ i.val`
  let V : Matrix (Fin k) (Fin k) ℂ := (Matrix.vandermonde ω)ᵀ
  have hV_unit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun h => hne (hω_inj h)
  have hCV : cyclicShift k * V = V * diagonal (fun t => (ω t)⁻¹) := by
    ext i t
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hi : i.val = 0
    · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
      · have hmod : (k - 1 + 1) % k = 0 := by
          rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        simp only [cyclicShift, hi, hmod, ↓reduceIte, one_mul, V, transpose_apply,
          vandermonde_apply, pow_zero, one_mul]
        have hpow : (ω t) ^ (k - 1) * ω t = 1 := by
          rw [← pow_succ, show k - 1 + 1 = k by omega, hω_pow t]
        exact eq_inv_of_mul_eq_one_left hpow
      · intro j _ hj
        have hne : 0 ≠ (j.val + 1) % k := by
          have hjlt : j.val + 1 < k := by
            have : j.val ≠ k - 1 := fun h => hj (Fin.ext h)
            omega
          rw [Nat.mod_eq_of_lt hjlt]
          omega
        simp [cyclicShift, hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin k)]
      · have hmod : (i.val - 1 + 1) % k = i.val := by
          rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        simp only [cyclicShift, hmod, ↓reduceIte, one_mul, V, transpose_apply, vandermonde_apply]
        have hpow : (ω t) ^ i.val = (ω t) ^ (i.val - 1) * ω t := by
          rw [← pow_succ, show i.val - 1 + 1 = i.val by omega]
        rw [hpow, mul_assoc, mul_inv_cancel₀ (hω_ne0 t), mul_one]
      · intro j _ hj
        have hne : i.val ≠ (j.val + 1) % k := by
          by_cases hjk : j.val + 1 = k
          · rw [hjk, Nat.mod_self]; exact hi
          · rw [Nat.mod_eq_of_lt (by omega)]
            intro heq; exact hj (Fin.ext (by dsimp; omega))
        simp [cyclicShift, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsim : V⁻¹ * cyclicShift k * V = diagonal (fun t => (ω t)⁻¹) := by
    rw [Matrix.mul_assoc, hCV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mul]
  exact pairRankLe_of_similar V hV_unit (hsim ▸ pairRankLe_diagonal (fun t => (ω t)⁻¹))

/-- For `k ≥ 2`, `jordanNilp k` differs from `cyclicShift k` by 1 rank-1 matrix, so
`PairRankLe 1 (jordanNilp k) (k + 1)`. -/
private lemma pairRankLe_jordanNilp {k : ℕ} (hk : 2 ≤ k) :
    PairRankLe (1 : Matrix (Fin k) (Fin k) ℂ) (jordanNilp k) (k + 1) := by
  have h1 := pairRankLe_cyclicShift (by omega : 1 ≤ k)
  have h2 := pairRankLe_rank1 (0 : ℂ) (-1 : ℂ)
    (Pi.single (⟨0, by omega⟩ : Fin k) 1) (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1)
  have hsum := pairRankLe_add h1 h2
  have hA : (1 : Matrix (Fin k) (Fin k) ℂ) + (0 : ℂ) • vecMulVec
      (Pi.single (⟨0, by omega⟩ : Fin k) 1) (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) = 1 := by simp
  have hB : cyclicShift k + (-1 : ℂ) • vecMulVec (Pi.single (⟨0, by omega⟩ : Fin k) 1)
      (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) = jordanNilp k := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Pi.single_apply, cyclicShift, jordanNilp, Fin.ext_iff]
    by_cases hj : j.val = k - 1
    · have hmod : (j.val + 1) % k = 0 := by rw [show j.val + 1 = k by omega, Nat.mod_self]
      have hnot : i.val ≠ k - 1 + 1 := by omega
      by_cases hi : i.val = 0
      · rw [hmod]; simp [hj, hi]
      · rw [hmod]; simp [hj, hi, hnot]
    · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hj, hmod]
  rwa [hA, hB] at hsum

/-- Fitting's lemma for an endomorphism of `Fin r → ℂ`: `ker (f ^ r)` and `range (f ^ r)`
form an `f`-invariant direct sum decomposition. -/
private lemma fitting_decomp {r : ℕ} (f : Module.End ℂ (Fin r → ℂ)) :
    LinearMap.ker (f ^ r) ⊓ LinearMap.range (f ^ r) = ⊥ ∧
    LinearMap.ker (f ^ r) ⊔ LinearMap.range (f ^ r) = ⊤ := by
  have hmono : ∀ a b : ℕ, a ≤ b → LinearMap.range (f ^ b) ≤ LinearMap.range (f ^ a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rintro _ ⟨x, rfl⟩
    exact ⟨(f ^ d) x, by rw [pow_add, mul_apply_eq_comp]⟩
  have hstab : ∀ k, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ j, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp, ih,
        ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← pow_succ', hk]
  -- There exists `k ≤ r` where `range (f ^ (k + 1)) = range (f ^ k)`
  have hex_k : ∃ k ≤ r, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ r, Module.finrank ℂ (LinearMap.range (f ^ (k + 1))) + 1 ≤
        Module.finrank ℂ (LinearMap.range (f ^ k)) := by
      intro k hk
      have hlt : LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) :=
        lt_of_le_of_ne (hmono k (k + 1) (Nat.le_succ k)) (hno k hk)
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hdesc : ∀ k ≤ r + 1, Module.finrank ℂ (LinearMap.range (f ^ k)) + k ≤ r := by
      intro k hk
      induction k with
      | zero =>
        have hle := Submodule.finrank_le (LinearMap.range (f ^ 0))
        rw [Module.finrank_fin_fun] at hle
        omega
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
    have := hdesc (r + 1) le_rfl
    omega
  obtain ⟨k, hkr, hk_eq⟩ := hex_k
  have h2r : LinearMap.range (f ^ (2 * r)) = LinearMap.range (f ^ r) := by
    have h1 : LinearMap.range (f ^ r) = LinearMap.range (f ^ k) := by
      simpa [Nat.add_sub_of_le hkr] using hstab k hk_eq (r - k)
    have h2 : LinearMap.range (f ^ (2 * r)) = LinearMap.range (f ^ k) := by
      simpa [Nat.add_sub_of_le (show k ≤ 2 * r by omega)] using hstab k hk_eq (2 * r - k)
    rw [h1, h2]
  have hdisj : LinearMap.ker (f ^ r) ⊓ LinearMap.range (f ^ r) = ⊥ := by
    -- `f^r` maps `range (f^r)` surjectively onto `range (f^(2*r)) = range (f^r)`, hence injectively
    let g : LinearMap.range (f ^ r) →ₗ[ℂ] LinearMap.range (f ^ r) :=
      LinearMap.codRestrict (LinearMap.range (f ^ r)) ((f ^ r).domRestrict _) (fun ⟨_, y, hy⟩ => by
        subst hy
        have hmem : (f ^ r) ((f ^ r) y) ∈ LinearMap.range (f ^ (2 * r)) :=
          ⟨y, by rw [two_mul, pow_add, mul_apply_eq_comp]⟩
        rwa [h2r] at hmem)
    have hg_surj : Function.Surjective g := by
      rintro ⟨x, hx⟩
      rw [← h2r] at hx
      rcases hx with ⟨y, rfl⟩
      refine ⟨⟨(f ^ r) y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
      change (f ^ r) ((f ^ r) y) = (f ^ (2 * r)) y
      rw [two_mul, pow_add, mul_apply_eq_comp]
    have hg_inj : Function.Injective g :=
      LinearMap.injective_iff_surjective.mpr hg_surj
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hgx : g ⟨x, hx.2⟩ = g 0 := Subtype.ext (by
      change (f ^ r) x = (f ^ r) 0
      rw [hx.1, map_zero])
    exact congrArg Subtype.val (hg_inj hgx)
  have hsup : LinearMap.ker (f ^ r) ⊔ LinearMap.range (f ^ r) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (f ^ r)) (LinearMap.range (f ^ r))
    rw [hdisj, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ r)
    rw [Module.finrank_fin_fun] at h2 ⊢
    omega
  exact ⟨hdisj, hsup⟩

/-- Square case of the upper bound: for every `M : Matrix (Fin r) (Fin r) ℂ`,
`PairRankLe 1 M (r + r / 2)`. -/
private lemma pairRankLe_id_square :
    ∀ r (M : Matrix (Fin r) (Fin r) ℂ), PairRankLe (1 : Matrix (Fin r) (Fin r) ℂ) M (r + r / 2) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro M
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by ext i; exact Fin.elim0 i
      have hM : M = 0 := by ext i; exact Fin.elim0 i
      rw [h1, hM]
      exact pairRankLe_zero
    by_cases hr1 : r = 1
    · subst hr1
      have hM : M = diagonal (fun i => M i i) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hM]
      exact pairRankLe_diagonal (fun i => M i i)
    -- Now `r ≥ 2`; pick an eigenvalue `c` of `toLin' M` and shift `M' = M - c • 1`
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Fin r → ℂ) := inferInstance
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toLin' M)
    obtain ⟨v₀, hv₀⟩ := hc.exists_hasEigenvector
    apply pairRankLe_id_of_shift c
    let M' : Matrix (Fin r) (Fin r) ℂ := M - c • 1
    let f : Module.End ℂ (Fin r → ℂ) := toLin' M'
    have hf_v0 : f v₀ = 0 := by
      change (M - c • 1).mulVec v₀ = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec]
      have hmv : M.mulVec v₀ = c • v₀ := hv₀.apply_eq_smul
      rw [hmv, sub_self]
    have hker_ne_bot : LinearMap.ker (f ^ r) ≠ ⊥ := by
      intro hbot
      have hmem : v₀ ∈ LinearMap.ker (f ^ r) := by
        change (f ^ r) v₀ = 0
        have hpow : (f ^ r) v₀ = (f ^ (r - 1)) (f v₀) := by
          rw [← mul_apply_eq_comp, ← pow_succ, show r - 1 + 1 = r by omega]
        rw [hpow, hf_v0, map_zero]
      rw [hbot] at hmem
      exact hv₀.2 hmem
    have ⟨hdisj, hsup⟩ := fitting_decomp f
    by_cases hRbot : LinearMap.range (f ^ r) = ⊥
    · -- `f ^ r = 0`, so `f` is nilpotent
      have hfr0 : f ^ r = 0 := LinearMap.range_eq_bot.mp hRbot
      by_cases hf0 : f = 0
      · have hM'0 : M' = diagonal (fun _ => 0) := by
          ext i j
          have h := congrFun (LinearMap.congr_fun hf0 (Pi.single j 1)) i
          simpa [f, toLin'_apply, mulVec, dotProduct, Pi.single_apply] using h
        change PairRankLe 1 M' (r + r / 2)
        rw [hM'0]
        exact pairRankLe_mono (pairRankLe_diagonal _) (by omega)
      · -- Minimal `k` with `f ^ k = 0`; since `f ≠ 0`, `2 ≤ k ≤ r`
        classical
        have hex : ∃ k, f ^ k = 0 := ⟨r, hfr0⟩
        let k := Nat.find hex
        have hfk0 : f ^ k = 0 := Nat.find_spec hex
        have hkr : k ≤ r := Nat.find_min' hex hfr0
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with hk0 | hk1
          · rw [hk0, pow_zero] at hfk0
            exact hv₀.2 (by simpa using LinearMap.congr_fun hfk0 v₀)
          · rw [hk1, pow_one] at hfk0
            exact hf0 hfk0
        have hfk1_ne : f ^ (k - 1) ≠ 0 := Nat.find_min hex (by omega)
        -- Pick `v` with `(f ^ (k - 1)) v ≠ 0`
        have hex_v : ∃ v : Fin r → ℂ, (f ^ (k - 1)) v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hfk1_ne (LinearMap.ext hall)
        obtain ⟨v, hv⟩ := hex_v
        -- Pick a linear functional `φ : (Fin r → ℂ) →ₗ[ℂ] ℂ` with `φ ((f ^ (k - 1)) v) = 1`
        have hex_φ : ∃ φ : (Fin r → ℂ) →ₗ[ℂ] ℂ, φ ((f ^ (k - 1)) v) = 1 := by
          let L0 := Submodule.span ℂ {(f ^ (k - 1)) v}
          obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L0
          let i0 : Fin r := Classical.choose (Function.ne_iff.mp hv)
          have hi0 : (f ^ (k - 1)) v i0 ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hv)
          exact ⟨((f ^ (k - 1)) v i0)⁻¹ • LinearMap.proj i0, by
            simp [inv_mul_cancel₀ hi0]⟩
        obtain ⟨φ, hφ⟩ := hex_φ
        -- Cyclic subspace `W = span {f^j v | j < k}` and invariant complement `U = ⨅ j < k, ker (φ ∘ f^j)`
        let bvec : Fin k → (Fin r → ℂ) := fun j => (f ^ j.val) v
        let W : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ (Set.range bvec)
        let ψ : (Fin r → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
          { toFun := fun x j => φ ((f ^ j.val) x)
            map_add' := fun x y => by ext j; simp
            map_smul' := fun a x => by ext j; simp }
        let U : Submodule ℂ (Fin r → ℂ) := LinearMap.ker ψ
        have hbvec_li : LinearIndependent ℂ bvec := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          -- Show `g j = 0` by strong induction on `j.val`
          have hzero : ∀ j : ℕ, (hj : j < k) → g ⟨j, hj⟩ = 0 := by
            intro j
            induction j using Nat.strong_induction_on with
            | ind j ihj =>
              intro hj
              have happly := congrArg (fun x => φ ((f ^ (k - 1 - j)) x)) hg
              simp only [map_zero, map_sum, map_smul, smul_eq_mul] at happly
              have hterm : ∀ i : Fin k, (f ^ (k - 1 - j)) (bvec i) = (f ^ (k - 1 - j + i.val)) v := by
                intro i; dsimp only [bvec]; rw [pow_add, mul_apply_eq_comp]
              simp_rw [hterm] at happly
              have hsum_single : ∑ i : Fin k, g i * φ ((f ^ (k - 1 - j + i.val)) v) = g ⟨j, hj⟩ := by
                rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
                · rw [show k - 1 - j + j = k - 1 by omega, hφ, mul_one]
                · intro i _ hi
                  by_cases hij : i.val < j
                  · rw [ihj i.val hij i.isLt, zero_mul]
                  · have hge : k ≤ k - 1 - j + i.val := by
                      have hne : i.val ≠ j := fun h => hi (Fin.ext h)
                      omega
                    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
                    rw [hd, pow_add, mul_apply_eq_comp, hfk0]
                    simp
                · intro h; exact absurd (Finset.mem_univ _) h
              rwa [hsum_single] at happly
          intro j
          exact hzero j.val j.isLt
        have hW_disj_U : W ⊓ U = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x ⟨hxW, hxU⟩
          change x ∈ Submodule.span ℂ (Set.range bvec) at hxW
          rw [Submodule.mem_span_range_iff_exists_fun] at hxW
          rcases hxW with ⟨g, rfl⟩
          have hzero : ∀ j : ℕ, (hj : j < k) → g ⟨j, hj⟩ = 0 := by
            intro j
            induction j using Nat.strong_induction_on with
            | ind j ihj =>
              intro hj
              have hψ0 : φ ((f ^ (k - 1 - j)) (∑ i : Fin k, g i • bvec i)) = 0 :=
                congrFun hxU ⟨k - 1 - j, by omega⟩
              simp only [map_sum, map_smul, smul_eq_mul] at hψ0
              have hterm : ∀ i : Fin k, (f ^ (k - 1 - j)) (bvec i) = (f ^ (k - 1 - j + i.val)) v := by
                intro i; dsimp only [bvec]; rw [pow_add, mul_apply_eq_comp]
              simp_rw [hterm] at hψ0
              have hsum_single : ∑ i : Fin k, g i * φ ((f ^ (k - 1 - j + i.val)) v) = g ⟨j, hj⟩ := by
                rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
                · rw [show k - 1 - j + j = k - 1 by omega, hφ, mul_one]
                · intro i _ hi
                  by_cases hij : i.val < j
                  · rw [ihj i.val hij i.isLt, zero_mul]
                  · have hge : k ≤ k - 1 - j + i.val := by
                      have hne : i.val ≠ j := fun h => hi (Fin.ext h)
                      omega
                    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
                    rw [hd, pow_add, mul_apply_eq_comp, hfk0]
                    simp
                · intro h; exact absurd (Finset.mem_univ _) h
              rwa [hsum_single] at hψ0
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hzero i.val i.isLt, zero_smul]
        have hW_dim : Module.finrank ℂ W = k := by
          rw [finrank_span_eq_card hbvec_li, Fintype.card_fin]
        have hU_dim_ge : r - k ≤ Module.finrank ℂ U := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          have hle : Module.finrank ℂ (LinearMap.range ψ) ≤ k := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ψ)
          rw [Module.finrank_fin_fun] at hrn
          change r - k ≤ Module.finrank ℂ (LinearMap.ker ψ)
          omega
        have hW_sup_U : W ⊔ U = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [hW_disj_U, finrank_bot, add_zero, hW_dim] at h1
          have hle := Submodule.finrank_le (W ⊔ U)
          rw [Module.finrank_fin_fun] at hle ⊢
          omega
        have hU_dim : Module.finrank ℂ U = r - k := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [hW_sup_U, hW_disj_U, finrank_top, finrank_bot, add_zero, hW_dim,
            Module.finrank_fin_fun] at h1
          omega
        have hW_inv : ∀ x ∈ W, M'.mulVec x ∈ W := by
          intro x hx
          rw [Submodule.mem_span_range_iff_exists_fun] at hx
          rcases hx with ⟨g, rfl⟩
          change f (∑ j : Fin k, g j • bvec j) ∈ W
          rw [map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hfj : f (bvec j) = (f ^ (j.val + 1)) v := by
            dsimp only [bvec]; rw [pow_succ', mul_apply_eq_comp]
          rw [hfj]
          by_cases hj : j.val + 1 < k
          · exact Submodule.subset_span ⟨⟨j.val + 1, hj⟩, rfl⟩
          · have heq : j.val + 1 = k := by omega
            rw [heq, hfk0]
            exact W.zero_mem
        have hU_inv : ∀ x ∈ U, M'.mulVec x ∈ U := by
          intro x hx
          change ψ (f x) = 0
          ext j
          change φ ((f ^ j.val) (f x)) = 0
          have hpow : (f ^ j.val) (f x) = (f ^ (j.val + 1)) x := by
            rw [pow_succ, mul_apply_eq_comp]
          rw [hpow]
          by_cases hj : j.val + 1 < k
          · exact congrFun hx ⟨j.val + 1, hj⟩
          · have heq : j.val + 1 = k := by omega
            rw [heq, hfk0]
            simp
        -- Decompose `M'` on `W ⊕ U`
        obtain ⟨M₁, M₂, hM₁_act, hdecomp⟩ :=
          pairRankLe_id_of_direct_sum M' W U hW_disj_U hW_sup_U hW_inv hU_inv
        -- Show `M₁` is similar to `jordanNilp k` (via change of basis from `finBasis W` to `bvec`)
        have hM₁_rank : PairRankLe (1 : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)
            M₁ (k + 1) := by
          let eW : Fin k ≃ Fin (Module.finrank ℂ W) := finCongr hW_dim.symm
          -- Basis `bvec` of `W`
          let bW_std : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
          -- Matrix `S` expressing `bvec (eW.symm j)` in basis `bW_std`
          let S : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
            fun i j => bW_std.repr ⟨bvec (eW.symm j), Submodule.subset_span ⟨eW.symm j, rfl⟩⟩ i
          have hS_unit : IsUnit S.det := by
            have hker : LinearMap.ker (toLin' S) = ⊥ := by
              rw [Submodule.eq_bot_iff]
              intro g hg
              have hsum_W : ∑ j : Fin (Module.finrank ℂ W), g j • bvec (eW.symm j) = 0 := by
                have hrepr : bW_std.repr (∑ j : Fin (Module.finrank ℂ W),
                    g j • (⟨bvec (eW.symm j), Submodule.subset_span ⟨eW.symm j, rfl⟩⟩ : W)) = 0 := by
                  ext i
                  have hi := congrFun hg i
                  simp only [toLin'_apply, mulVec, dotProduct, Pi.zero_apply] at hi
                  simp only [map_sum, map_smul, Finsupp.coe_zero, Pi.zero_apply]
                  rw [show (∑ x : Fin (Module.finrank ℂ W),
                    g x • bW_std.repr ⟨bvec (eW.symm x), Submodule.subset_span ⟨eW.symm x, rfl⟩⟩) i =
                    ∑ x : Fin (Module.finrank ℂ W),
                      g x * bW_std.repr ⟨bvec (eW.symm x), Submodule.subset_span ⟨eW.symm x, rfl⟩⟩ i by
                    simp [smul_eq_mul]]
                  rw [← hi]
                  refine Finset.sum_congr rfl fun j _ => mul_comm _ _
                have h0 : ∑ j : Fin (Module.finrank ℂ W),
                    g j • (⟨bvec (eW.symm j), Submodule.subset_span ⟨eW.symm j, rfl⟩⟩ : W) = 0 :=
                  bW_std.repr.injective (by simpa using hrepr)
                simpa [Submodule.coe_sum, SetLike.val_smul] using
                  congrArg Subtype.val h0
              have hli' : LinearIndependent ℂ (fun j : Fin (Module.finrank ℂ W) => bvec (eW.symm j)) :=
                hbvec_li.comp eW.symm eW.symm.injective
              ext j
              exact Fintype.linearIndependent_iff.mp hli' g hsum_W j
            have hdet : S.det ≠ 0 := by
              intro h0
              obtain ⟨c, hc0, hSc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
              exact hc0 (by
                have : c ∈ LinearMap.ker (toLin' S) := hSc
                rw [hker] at this; exact this)
            exact isUnit_iff_ne_zero.mpr hdet
          -- Check `M₁ * S = S * J'` where `J'` is `jordanNilp k` reindexed by `eW`
          let J' : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
            fun i j => jordanNilp k (eW.symm i) (eW.symm j)
          have hMS : M₁ * S = S * J' := by
            ext i j
            -- Apply `hM₁_act` to `x = S.col j`
            have hcol : ∑ a : Fin (Module.finrank ℂ W), S a j • ((bW_std a : W) : Fin r → ℂ) =
                bvec (eW.symm j) := by
              have hval := congrArg Subtype.val
                (bW_std.sum_repr ⟨bvec (eW.symm j), Submodule.subset_span ⟨eW.symm j, rfl⟩⟩)
              simp only [Submodule.coe_sum, SetLike.val_smul] at hval
              exact hval
            have hact := hM₁_act (fun a => S a j)
            rw [hcol] at hact
            have hLHS : M'.mulVec (bvec (eW.symm j)) =
                ∑ a : Fin (Module.finrank ℂ W), (S * J') a j • ((bW_std a : W) : Fin r → ℂ) := by
              have hfj : M'.mulVec (bvec (eW.symm j)) = (f ^ ((eW.symm j).val + 1)) v := by
                change f ((f ^ (eW.symm j).val) v) = _; rw [pow_succ', mul_apply_eq_comp]
              rw [hfj]
              by_cases hjlt : (eW.symm j).val + 1 < k
              · let j' : Fin (Module.finrank ℂ W) := eW ⟨(eW.symm j).val + 1, hjlt⟩
                have hSJ : ∀ a, (S * J') a j = S a j' := by
                  intro a
                  rw [Matrix.mul_apply, Finset.sum_eq_single j']
                  · simp [J', j', jordanNilp]
                  · intro b _ hb
                    have hne : (eW.symm b).val ≠ (eW.symm j).val + 1 := by
                      intro heq
                      apply hb
                      apply eW.symm.injective
                      exact Fin.ext (by simpa [j'] using heq)
                    simp [J', jordanNilp, hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hSJ]
                have := bW_std.sum_repr ⟨bvec (eW.symm j'), Submodule.subset_span ⟨eW.symm j', rfl⟩⟩
                have hval := congrArg Subtype.val this
                simp only [Submodule.coe_sum, SetLike.val_smul, j',
                  Equiv.symm_apply_apply] at hval
                exact hval.symm
              · have heq : (eW.symm j).val + 1 = k := by omega
                rw [heq, hfk0, LinearMap.zero_apply]
                have hSJ0 : ∀ a, (S * J') a j = 0 := by
                  intro a
                  rw [Matrix.mul_apply]
                  refine Finset.sum_eq_zero fun b _ => ?_
                  have hne : (eW.symm b).val ≠ (eW.symm j).val + 1 := by omega
                  simp [J', jordanNilp, hne]
                simp [hSJ0]
            have hlin_eq : ∑ a : Fin (Module.finrank ℂ W),
                ((M₁.mulVec (fun a => S a j)) a - (S * J') a j) • (bW_std a : W) = 0 := by
              apply Subtype.ext
              simp only [Submodule.coe_sum, SetLike.val_smul, sub_smul,
                Finset.sum_sub_distrib, ZeroMemClass.coe_zero]
              rw [← hact, hLHS, sub_self]
            have hzero_i := Fintype.linearIndependent_iff.mp bW_std.linearIndependent
              (fun a => (M₁.mulVec (fun a => S a j)) a - (S * J') a j) hlin_eq i
            have hM1S : (M₁ * S) i j = (M₁.mulVec (fun a => S a j)) i := by
              simp [Matrix.mul_apply, mulVec, dotProduct]
            rw [hM1S]
            exact sub_eq_zero.mp hzero_i
          have hsim : S⁻¹ * M₁ * S = J' := by
            rw [Matrix.mul_assoc, hMS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_unit,
              Matrix.one_mul]
          have hJ'_rank : PairRankLe (1 : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)
              J' (k + 1) := by
            let P_e : Matrix (Fin (Module.finrank ℂ W)) (Fin k) ℂ :=
              fun i j => if eW.symm i = j then 1 else 0
            let Q_e : Matrix (Fin k) (Fin (Module.finrank ℂ W)) ℂ :=
              fun i j => if i = eW.symm j then 1 else 0
            have h1 := pairRankLe_mul P_e Q_e (pairRankLe_jordanNilp hk2)
            have hA : P_e * (1 : Matrix (Fin k) (Fin k) ℂ) * Q_e = 1 := by
              ext i j
              rw [Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single (eW.symm i)]
              · simp [P_e, Q_e, Matrix.one_apply, eW.symm.injective.eq_iff]
              · intro t _ ht; simp [P_e, ht.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hB : P_e * jordanNilp k * Q_e = J' := by
              ext i j
              rw [Matrix.mul_apply, Finset.sum_eq_single (eW.symm j)]
              · rw [Matrix.mul_apply, Finset.sum_eq_single (eW.symm i)]
                · simp [P_e, Q_e, J']
                · intro t _ ht; simp [P_e, ht.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro t _ ht; simp [Q_e, ht]
              · intro h; exact absurd (Finset.mem_univ _) h
            rwa [hA, hB] at h1
          exact pairRankLe_of_similar S hS_unit (hsim ▸ hJ'_rank)
        have hM₂_rank : PairRankLe (1 : Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ)
            M₂ (Module.finrank ℂ U + Module.finrank ℂ U / 2) :=
          ih (Module.finrank ℂ U) (by omega) M₂
        exact pairRankLe_mono (hdecomp _ _ hM₁_rank hM₂_rank) (by omega)
    · -- `range (f ^ r) ≠ ⊥` and `ker (f ^ r) ≠ ⊥`: proper direct sum decomposition!
      have hK_pos : 0 < Module.finrank ℂ (LinearMap.ker (f ^ r)) :=
        Nat.pos_of_ne_zero fun h => hker_ne_bot (Submodule.finrank_eq_zero.mp h)
      have hR_pos : 0 < Module.finrank ℂ (LinearMap.range (f ^ r)) :=
        Nat.pos_of_ne_zero fun h => hRbot (Submodule.finrank_eq_zero.mp h)
      have hsum_dim : Module.finrank ℂ (LinearMap.ker (f ^ r)) +
          Module.finrank ℂ (LinearMap.range (f ^ r)) = r := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ r)
        rw [Module.finrank_fin_fun] at h1; omega
      have hK_inv : ∀ x ∈ LinearMap.ker (f ^ r), M'.mulVec x ∈ LinearMap.ker (f ^ r) := by
        intro x hx
        change (f ^ r) (f x) = 0
        rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
      have hR_inv : ∀ x ∈ LinearMap.range (f ^ r), M'.mulVec x ∈ LinearMap.range (f ^ r) := by
        rintro _ ⟨y, rfl⟩
        exact ⟨f y, by
          change (f ^ r) (f y) = f ((f ^ r) y)
          rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
      obtain ⟨M₁, M₂, _, hdecomp⟩ :=
        pairRankLe_id_of_direct_sum M' (LinearMap.ker (f ^ r)) (LinearMap.range (f ^ r))
          hdisj hsup hK_inv hR_inv
      have h₁ := ih _ (by omega) M₁
      have h₂ := ih _ (by omega) M₂
      exact pairRankLe_mono (hdecomp _ _ h₁ h₂) (by omega)

/-! ### Part 5: Pole Placement, Diagonal Sylvester & General `(m, n)` Upper Bound -/

/-- Helper: a matrix with linearly independent columns has unit determinant. -/
private lemma isUnit_det_of_linearIndependent_cols {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hli : LinearIndependent ℂ (fun j : Fin d => fun i : Fin d => M i j)) :
    IsUnit M.det := by
  have hker : LinearMap.ker (toLin' M) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ j : Fin d, c j • (fun i : Fin d => M i j) = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [toLin'_apply, mulVec, dotProduct, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    ext j
    exact Fintype.linearIndependent_iff.mp hli c hsum j
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc0 (by
      have : c ∈ LinearMap.ker (toLin' M) := hMc
      rw [hker] at this; exact this)
  exact isUnit_iff_ne_zero.mpr hdet

/-- Helper: extend a nonzero vector `v₀ : Fin r → ℂ` to an invertible matrix whose last column is `v₀`. -/
private lemma exists_inv_matrix_last_col {r : ℕ} (hr : 1 ≤ r) (v₀ : Fin r → ℂ) (hv₀ : v₀ ≠ 0) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, IsUnit Q.det ∧
      (fun i => Q i ⟨r - 1, by omega⟩) = v₀ := by
  let L : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ {v₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀
  have hW_dim : Module.finrank ℂ W = r - 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hL_dim,
      Module.finrank_fin_fun] at h1
    omega
  let bW : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
  let cols : Fin r → (Fin r → ℂ) := fun j =>
    if hj : j.val < r - 1 then (bW ⟨j.val, by omega⟩ : Fin r → ℂ) else v₀
  let Q : Matrix (Fin r) (Fin r) ℂ := fun i j => cols j i
  have hQ_li : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), c j • cols j) +
        c ⟨r - 1, by omega⟩ • v₀ = 0 := by
      have h1 : ∑ j : Fin r, c j • cols j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), c j • cols j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < r - 1), c j • cols j) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1] at hc
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < r - 1), c j • cols j =
          c ⟨r - 1, by omega⟩ • v₀ := by
        rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
        · simp [cols]
        · intro j hj hne
          have hge : ¬ j.val < r - 1 := (Finset.mem_filter.mp hj).2
          exfalso; apply hne; exact Fin.ext (by dsimp; omega)
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) h
      rwa [h2] at hc
    have hW_mem : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), c j • cols j ∈ W := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      have hlt : j.val < r - 1 := (Finset.mem_filter.mp hj).2
      simp only [cols, hlt, ↓reduceDIte]
      exact (bW ⟨j.val, by omega⟩).2
    have hL_mem : c ⟨r - 1, by omega⟩ • v₀ ∈ L :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
    have hc_last_mem : c ⟨r - 1, by omega⟩ • v₀ ∈ L ⊓ W := by
      refine ⟨hL_mem, ?_⟩
      have : c ⟨r - 1, by omega⟩ • v₀ =
          -(∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), c j • cols j) :=
        eq_neg_of_add_eq_zero_right hsplit
      rw [this]
      exact W.neg_mem hW_mem
    rw [hW.inf_eq_bot] at hc_last_mem
    have hc_last0 : c ⟨r - 1, by omega⟩ = 0 := by
      rcases smul_eq_zero.mp hc_last_mem with h0 | hv0
      · exact h0
      · exact absurd hv0 hv₀
    have hW_sum0 : (∑ a : Fin (Module.finrank ℂ W),
        c ⟨a.val, by omega⟩ • bW a : W) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have heq : ∑ a : Fin (Module.finrank ℂ W), (c ⟨a.val, by omega⟩ • bW a : Fin r → ℂ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), c j • cols j := by
        let f : Fin (Module.finrank ℂ W) → Fin r := fun a => ⟨a.val, by omega⟩
        have hf_inj : Function.Injective f := fun a₁ a₂ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; exact this)
        have himg : Finset.univ.image f = Finset.univ.filter (fun j : Fin r => j.val < r - 1) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨a, rfl⟩; dsimp [f]; omega
          · intro hj; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
        rw [← himg, Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hlt : (f a).val < r - 1 := by dsimp [f]; omega
        simp [cols, hlt, f]
      simp only [SetLike.val_smul]
      rw [heq]
      simpa [hc_last0] using hsplit
    intro j
    by_cases hj : j.val < r - 1
    · exact Fintype.linearIndependent_iff.mp bW.linearIndependent
        (fun a => c ⟨a.val, by omega⟩) hW_sum0 ⟨j.val, by omega⟩
    · have : j = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hc_last0
  refine ⟨Q, isUnit_det_of_linearIndependent_cols Q hQ_li, ?_⟩
  ext i
  simp [Q, cols]

/-- Heymann's Lemma: for a controllable pair `(C₁, D₁)` with `d ≥ 1`, there exist a column `j₀`
of `D₁` and feedback `K` such that `(C₁ + D₁ * K, D₁.col j₀)` is single-input controllable. -/
private lemma heymann_single_input {d k : ℕ} (hd : 1 ≤ d)
    (C₁ : Matrix (Fin d) (Fin d) ℂ) (D₁ : Matrix (Fin d) (Fin k) ℂ)
    (hctrl : ⨆ j : ℕ, Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁)) = ⊤) :
    ∃ (j₀ : Fin k) (K : Matrix (Fin k) (Fin d) ℂ),
      LinearIndependent ℂ (fun i : Fin d =>
        ((C₁ + D₁ * K) ^ i.val).mulVec (D₁.mulVec (Pi.single j₀ 1))) := by
  classical
  -- First find a nonzero column `j₀` of `D₁`
  have hex_j0 : ∃ j₀ : Fin k, D₁.mulVec (Pi.single j₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hD0 : LinearMap.range (toLin' D₁) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : ℂ) := by
        ext j; simp [Pi.single_apply]
      rw [hx, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, toLin'_apply, hall j, smul_zero]
    have hbot : (⨆ j : ℕ, Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁))) = ⊥ := by
      simp [hD0]
    rw [hbot] at hctrl
    have hdim := congrArg (fun S : Submodule ℂ (Fin d → ℂ) => Module.finrank ℂ S) hctrl
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at hdim
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let b : Fin d → ℂ := D₁.mulVec (Pi.single j₀ 1)
  -- Construct `v : Fin s → (Fin d → ℂ)` and `u : Fin s → (Fin k → ℂ)` by induction on `s` (`1 ≤ s ≤ d`)
  have hbuild : ∀ (s : ℕ) (_hs : 1 ≤ s), s ≤ d →
      ∃ (v : Fin s → (Fin d → ℂ)) (u : Fin s → (Fin k → ℂ)),
        v ⟨0, by omega⟩ = b ∧
        LinearIndependent ℂ v ∧
        ∀ (i : Fin s) (hi : i.val + 1 < s),
          v ⟨i.val + 1, hi⟩ = C₁.mulVec (v i) + D₁.mulVec (u i) := by
    intro s hs hsd
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨fun _ => b, fun _ => 0, rfl, ?_, fun i hi => by omega⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        fin_cases i
        have h0 : g 0 • b = 0 := by simpa using hg
        exact (smul_eq_zero.mp h0).resolve_right hj₀
      · obtain ⟨v, u, hv0, hv_li, hv_step⟩ := ih (by omega) (by omega)
        let V : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range v)
        have hV_dim : Module.finrank ℂ V = s := by
          rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        have hV_ne_top : V ≠ ⊤ := by
          intro htop
          have := congrArg (fun S : Submodule ℂ (Fin d → ℂ) => Module.finrank ℂ S) htop
          rw [hV_dim, finrank_top, Module.finrank_fin_fun] at this
          omega
        -- Find `w : Fin k → ℂ` with `C₁ *ᵥ v (s - 1) + D₁ *ᵥ w ∉ V`
        have hex_w : ∃ w : Fin k → ℂ, C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w ∉ V := by
          by_contra hall
          push Not at hall
          have hlast : C₁.mulVec (v ⟨s - 1, by omega⟩) ∈ V := by
            simpa using hall 0
          have hD_le : LinearMap.range (toLin' D₁) ≤ V := by
            rintro _ ⟨w, rfl⟩
            have h1 := hall w
            have heq : D₁.mulVec w =
                (C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w) -
                C₁.mulVec (v ⟨s - 1, by omega⟩) := by abel
            change D₁.mulVec w ∈ V
            rw [heq]
            exact V.sub_mem h1 hlast
          have hC_inv : ∀ x ∈ V, C₁.mulVec x ∈ V := by
            intro x hx
            change x ∈ Submodule.span ℂ (Set.range v) at hx
            rw [Submodule.mem_span_range_iff_exists_fun] at hx
            rcases hx with ⟨g, rfl⟩
            change toLin' C₁ (∑ i : Fin s, g i • v i) ∈ V
            rw [map_sum]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [map_smul]
            refine Submodule.smul_mem _ _ ?_
            by_cases hi : i.val + 1 < s
            · have hstep := hv_step i hi
              have heq : C₁.mulVec (v i) = v ⟨i.val + 1, hi⟩ - D₁.mulVec (u i) := by
                rw [hstep]; abel
              change C₁.mulVec (v i) ∈ V
              rw [heq]
              exact V.sub_mem (Submodule.subset_span ⟨⟨i.val + 1, hi⟩, rfl⟩)
                (hD_le ⟨u i, rfl⟩)
            · have heq : i = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; exact hlast
          have hpow_le : ∀ j : ℕ,
              Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁)) ≤ V := by
            intro j
            induction j with
            | zero =>
              simpa [Matrix.toLin'_one] using hD_le
            | succ j ihj =>
              rintro _ ⟨x, hx, rfl⟩
              have h1 : (C₁ ^ j).mulVec x ∈ V := ihj ⟨x, hx, rfl⟩
              have h2 : (C₁ ^ (j + 1)).mulVec x = C₁.mulVec ((C₁ ^ j).mulVec x) := by
                rw [pow_succ', Matrix.mulVec_mulVec]
              change (C₁ ^ (j + 1)).mulVec x ∈ V
              rw [h2]
              exact hC_inv _ h1
          have htop_le : (⊤ : Submodule ℂ (Fin d → ℂ)) ≤ V := by
            rw [← hctrl]
            exact iSup_le hpow_le
          exact hV_ne_top (top_unique htop_le)
        obtain ⟨w, hw⟩ := hex_w
        let v' : Fin (s + 1) → (Fin d → ℂ) := fun i =>
          if hi : i.val < s then v ⟨i.val, hi⟩
          else C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w
        let u' : Fin (s + 1) → (Fin k → ℂ) := fun i =>
          if hi : i.val < s - 1 then u ⟨i.val, by omega⟩
          else if i.val = s - 1 then w
          else 0
        refine ⟨v', u', ?_, ?_, ?_⟩
        · simp [v', show 0 < s by omega, hv0]
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_castSucc] at hg
          have hcast : ∑ i : Fin s, g i.castSucc • v' i.castSucc = ∑ i : Fin s, g i.castSucc • v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [v', i.isLt]
          have hlast_eq : v' (Fin.last s) = C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w := by
            simp [v']
          rw [hcast, hlast_eq] at hg
          have hg_last : g (Fin.last s) = 0 := by
            by_contra hne0
            have hmem : C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w ∈ V := by
              have h1 : g (Fin.last s) • (C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w) =
                  -(∑ i : Fin s, g i.castSucc • v i) := eq_neg_of_add_eq_zero_right hg
              have h2 : C₁.mulVec (v ⟨s - 1, by omega⟩) + D₁.mulVec w =
                  (g (Fin.last s))⁻¹ • (-(∑ i : Fin s, g i.castSucc • v i)) := by
                rw [← h1, inv_smul_smul₀ hne0]
              rw [h2]
              exact V.smul_mem _ (V.neg_mem (Submodule.sum_mem _ fun i _ =>
                V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
            exact hw hmem
          have hsum0 : ∑ i : Fin s, g i.castSucc • v i = 0 := by
            simpa [hg_last] using hg
          intro i
          by_cases hi : i.val < s
          · have : i = (⟨i.val, hi⟩ : Fin s).castSucc := Fin.ext rfl
            rw [this]
            exact Fintype.linearIndependent_iff.mp hv_li (fun j => g j.castSucc) hsum0 ⟨i.val, hi⟩
          · have : i = Fin.last s := Fin.ext (by simp [Fin.last]; omega)
            rw [this]; exact hg_last
        · intro i hi
          by_cases hi2 : i.val < s - 1
          · have hlt : i.val + 1 < s := by omega
            have hi_lt : i.val < s := by omega
            simp only [v', u', hlt, hi_lt, hi2, ↓reduceDIte]
            exact hv_step ⟨i.val, hi_lt⟩ hlt
          · have hieq : i.val = s - 1 := by omega
            dsimp only [v', u']
            simp only [hieq]
            simp only [show ¬ (s - 1 + 1 < s) by omega, show s - 1 < s by omega,
              show ¬ (s - 1 < s - 1) by omega, ↓reduceDIte, ↓reduceIte]
  obtain ⟨v, u, hv0, hv_li, hv_step⟩ := hbuild d hd le_rfl
  -- Define `K` with `K *ᵥ v j = u j`
  let P_v : Matrix (Fin d) (Fin d) ℂ := fun i j => v j i
  have hPv_unit : IsUnit P_v.det := isUnit_det_of_linearIndependent_cols P_v hv_li
  let U_mat : Matrix (Fin k) (Fin d) ℂ := fun p j => u j p
  let K : Matrix (Fin k) (Fin d) ℂ := U_mat * P_v⁻¹
  have hKv : ∀ j : Fin d, K.mulVec (v j) = u j := by
    intro j
    have hvj : v j = P_v.mulVec (Pi.single j 1) := by
      ext i; simp [P_v, mulVec, dotProduct, Pi.single_apply]
    rw [hvj, Matrix.mulVec_mulVec]
    have hKP : K * P_v = U_mat := by
      dsimp only [K]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P_v hPv_unit, Matrix.mul_one]
    rw [hKP]
    ext p; simp [U_mat, mulVec, dotProduct, Pi.single_apply]
  have hpow : ∀ j : ℕ, (hj : j < d) → ((C₁ + D₁ * K) ^ j).mulVec b = v ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simp [hv0]
    | succ j ih =>
      intro hj
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, hKv ⟨j, by omega⟩]
      exact (hv_step ⟨j, by omega⟩ hj).symm
  refine ⟨j₀, K, ?_⟩
  have heq : (fun i : Fin d => ((C₁ + D₁ * K) ^ i.val).mulVec b) = v := by
    ext i x; rw [hpow i.val i.isLt]
  exact heq.symm ▸ hv_li

/-- Single-input pole placement: if `F^j b` (`j < d`) is a basis and `μ : Fin d → ℂ` is injective,
then there exist `y : Fin d → ℂ` and invertible `E` with `E⁻¹ * (F + vecMulVec b y) * E = diagonal μ`. -/
private lemma single_input_pole_placement {d : ℕ} (hd : 1 ≤ d)
    (F : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ)
    (hli : LinearIndependent ℂ (fun j : Fin d => (F ^ j.val).mulVec b))
    (μ : Fin d → ℂ) (hμ : Function.Injective μ) :
    ∃ (y : Fin d → ℂ) (E : Matrix (Fin d) (Fin d) ℂ),
      IsUnit E.det ∧ E⁻¹ * (F + vecMulVec b y) * E = diagonal μ := by
  classical
  let v : Fin d → (Fin d → ℂ) := fun j => (F ^ j.val).mulVec b
  have hv_span : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  have hFd_mem : (F ^ d).mulVec b ∈ Submodule.span ℂ (Set.range v) := by
    rw [hv_span]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hFd_mem
  obtain ⟨c, hc⟩ := hFd_mem
  -- Closed-form controllable canonical basis `w`
  let w : Fin d → (Fin d → ℂ) := fun j =>
    v ⟨d - 1 - j.val, by omega⟩ -
    ∑ r ∈ Finset.univ.filter (fun r : Fin d => j.val < r.val),
      c r • v ⟨r.val - 1 - j.val, by omega⟩
  have hw_last : w ⟨d - 1, by omega⟩ = b := by
    have hempty : Finset.univ.filter (fun r : Fin d => d - 1 < r.val) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    dsimp only [w]
    rw [hempty]
    simp [v]
  -- `w` is linearly independent (triangular in `v`)
  have hw_li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Prove `g ⟨j, hj⟩ = 0` by strong induction on `j`
    have hzero : ∀ j : ℕ, (hj : j < d) → g ⟨j, hj⟩ = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro hj
        -- Express `∑ i, g i • w i` as a linear combination of `v t` and extract coeff of `v (d - 1 - j)`
        have hcomb : ∃ α : Fin d → ℂ,
            ∑ i : Fin d, g i • w i = ∑ t : Fin d, α t • v t ∧
            α ⟨d - 1 - j, by omega⟩ = g ⟨j, hj⟩ := by
          -- Build `α` explicitly as a sum over `i ≥ j`
          let coeff : Fin d → Fin d → ℂ := fun i t =>
            (if t.val = d - 1 - i.val then 1 else 0) -
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => i.val < r.val),
              if t.val = r.val - 1 - i.val then c r else 0
          have hw_exp : ∀ i : Fin d, w i = ∑ t : Fin d, coeff i t • v t := by
            intro i
            simp only [w, coeff, sub_smul, Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single (⟨d - 1 - i.val, by omega⟩ : Fin d)]
              · simp
              · intro t _ ht
                have hne : t.val ≠ d - 1 - i.val := fun h => ht (Fin.ext h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp_rw [Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hlt : i.val < r.val := (Finset.mem_filter.mp hr).2
              rw [Finset.sum_eq_single (⟨r.val - 1 - i.val, by omega⟩ : Fin d)]
              · simp
              · intro t _ ht
                have hne : t.val ≠ r.val - 1 - i.val := fun h => ht (Fin.ext h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          refine ⟨fun t => ∑ i : Fin d, g i * coeff i t, ?_, ?_⟩
          · simp_rw [hw_exp, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_smul]
          · dsimp only
            rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin d)]
            · have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin d => j < r.val),
                  (if d - 1 - j = r.val - 1 - j then c r else 0) = 0 := by
                refine Finset.sum_eq_zero fun r hr => ?_
                have hlt : j < r.val := (Finset.mem_filter.mp hr).2
                have hne : d - 1 - j ≠ r.val - 1 - j := by omega
                simp [hne]
              dsimp only [coeff]
              rw [h2]; simp
            · intro i _ hi
              by_cases hij : i.val < j
              · rw [ihj i.val hij i.isLt, zero_mul]
              · have hgt : j < i.val := by
                  have hne : i.val ≠ j := fun h => hi (Fin.ext h)
                  omega
                have h1 : d - 1 - j ≠ d - 1 - i.val := by omega
                have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin d => i.val < r.val),
                    (if d - 1 - j = r.val - 1 - i.val then c r else 0) = 0 := by
                  refine Finset.sum_eq_zero fun r hr => ?_
                  have hlt : i.val < r.val := (Finset.mem_filter.mp hr).2
                  have hne : d - 1 - j ≠ r.val - 1 - i.val := by omega
                  simp [hne]
                dsimp only [coeff]
                rw [h2]; simp [h1]
            · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨α, hα_eq, hα_val⟩ := hcomb
        rw [hg] at hα_eq
        have hα0 := Fintype.linearIndependent_iff.mp hli α hα_eq.symm ⟨d - 1 - j, by omega⟩
        rwa [hα_val] at hα0
    intro j
    exact hzero j.val j.isLt
  -- Action of `F` on `w`: `F *ᵥ w 0 = c 0 • w (d-1)` and `F *ᵥ w j = w (j-1) + c j • w (d-1)` (`j > 0`)
  have hFv : ∀ t : Fin d, (ht : t.val + 1 < d) → F.mulVec (v t) = v ⟨t.val + 1, ht⟩ := by
    intro t ht
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hFw0 : F.mulVec (w ⟨0, by omega⟩) = c ⟨0, by omega⟩ • w ⟨d - 1, by omega⟩ := by
    rw [hw_last]
    have h1 : F.mulVec (w ⟨0, by omega⟩) =
        F.mulVec (v ⟨d - 1, by omega⟩) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin d => 0 < r.val),
          c r • F.mulVec (v ⟨r.val - 1, by omega⟩) := by
      dsimp only [w]
      change toLin' F _ = _
      simp only [Nat.sub_zero, map_sub, map_sum, map_smul, toLin'_apply]
    rw [h1]
    have htop : F.mulVec (v ⟨d - 1, by omega⟩) = ∑ r : Fin d, c r • v r := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, ← pow_succ', show d - 1 + 1 = d by omega, ← hc]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin d => 0 < r.val),
        c r • F.mulVec (v ⟨r.val - 1, by omega⟩) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin d => 0 < r.val), c r • v r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrpos : 0 < r.val := (Finset.mem_filter.mp hr).2
      rw [hFv ⟨r.val - 1, by omega⟩ (by dsimp; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [htop, hrest]
    have hsplit : ∑ r : Fin d, c r • v r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin d => 0 < r.val), c r • v r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin d => ¬ 0 < r.val), c r • v r) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h0term : ∑ r ∈ Finset.univ.filter (fun r : Fin d => ¬ 0 < r.val), c r • v r =
        c ⟨0, by omega⟩ • b := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp [v]
      · intro r hr hne
        have : ¬ 0 < r.val := (Finset.mem_filter.mp hr).2
        exfalso; exact hne (Fin.ext (by dsimp; omega))
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) h
    rw [hsplit, h0term, add_sub_cancel_left]
  have hFw_pos : ∀ j : Fin d, (hj : 0 < j.val) →
      F.mulVec (w j) = w ⟨j.val - 1, by omega⟩ + c j • w ⟨d - 1, by omega⟩ := by
    intro j hj
    rw [hw_last]
    have h1 : F.mulVec (w j) =
        F.mulVec (v ⟨d - 1 - j.val, by omega⟩) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin d => j.val < r.val),
          c r • F.mulVec (v ⟨r.val - 1 - j.val, by omega⟩) := by
      dsimp only [w]
      change toLin' F _ = _
      simp only [map_sub, map_sum, map_smul, toLin'_apply]
    rw [h1, hFv ⟨d - 1 - j.val, by omega⟩ (by dsimp; omega)]
    have hlead : (⟨d - 1 - j.val + 1, by omega⟩ : Fin d) = ⟨d - 1 - (j.val - 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hlead]
    have hsum1 : ∑ r ∈ Finset.univ.filter (fun r : Fin d => j.val < r.val),
        c r • F.mulVec (v ⟨r.val - 1 - j.val, by omega⟩) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin d => j.val < r.val),
          c r • v ⟨r.val - 1 - (j.val - 1), by omega⟩ := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : j.val < r.val := (Finset.mem_filter.mp hr).2
      rw [hFv ⟨r.val - 1 - j.val, by omega⟩ (by dsimp; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [hsum1]
    have hfilt : Finset.univ.filter (fun r : Fin d => j.val - 1 < r.val) =
        insert j (Finset.univ.filter (fun r : Fin d => j.val < r.val)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hj_not : j ∉ Finset.univ.filter (fun r : Fin d => j.val < r.val) := by simp
    dsimp only [w]
    rw [hfilt, Finset.sum_insert hj_not]
    have hvj0 : v ⟨j.val - 1 - (j.val - 1), by omega⟩ = b := by
      have : (⟨j.val - 1 - (j.val - 1), by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; simp [v]
    rw [hvj0]
    abel
  -- Target polynomial `q(X) = ∏ t, (X - μ t)`
  let q : Polynomial ℂ := ∏ t : Fin d, (Polynomial.X - Polynomial.C (μ t))
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (μ t)
  have hq_deg : q.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (μ t)]
    simp
  let a : Fin d → ℂ := fun j => -(q.coeff j.val)
  have hμ_pow : ∀ t : Fin d, (μ t) ^ d = ∑ j : Fin d, a j * (μ t) ^ j.val := by
    intro t
    have heval0 : q.eval (μ t) = 0 := by
      dsimp only [q]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp)
    rw [Polynomial.eval_eq_sum_range, hq_deg, Finset.sum_range_succ,
      ← hq_deg, hq_monic.coeff_natDegree, one_mul, hq_deg] at heval0
    have hsum_eq : ∑ i ∈ Finset.range d, q.coeff i * (μ t) ^ i =
        -(∑ j : Fin d, a j * (μ t) ^ j.val) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * (μ t) ^ i)]
      simp only [a, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [hsum_eq] at heval0
    rw [add_comm] at heval0
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact heval0)
  -- Choose `y : Fin d → ℂ` with `dotProduct y (w j) = a j - c j`
  let W_mat : Matrix (Fin d) (Fin d) ℂ := fun i j => w j i
  have hW_unit : IsUnit W_mat.det := isUnit_det_of_linearIndependent_cols W_mat hw_li
  have hWT_unit : IsUnit W_matᵀ.det := by rwa [Matrix.det_transpose]
  let y : Fin d → ℂ := (W_matᵀ)⁻¹.mulVec (fun j => a j - c j)
  have hyw : ∀ j : Fin d, dotProduct y (w j) = a j - c j := by
    intro j
    have h1 : W_matᵀ.mulVec y = fun j => a j - c j := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W_matᵀ hWT_unit, one_mulVec]
    have h2 := congrFun h1 j
    simp only [mulVec, dotProduct, W_mat] at h2
    simp only [dotProduct]
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Verify `F' = F + vecMulVec b y` has eigenvectors `e t = ∑ j, (μ t)^j • w j`
  let F' : Matrix (Fin d) (Fin d) ℂ := F + vecMulVec b y
  have hF'w0 : F'.mulVec (w ⟨0, by omega⟩) = a ⟨0, by omega⟩ • w ⟨d - 1, by omega⟩ := by
    dsimp only [F']
    rw [Matrix.add_mulVec, hFw0, Matrix.vecMulVec_mulVec, hyw ⟨0, by omega⟩, hw_last,
      op_smul_eq_smul, ← add_smul]
    congr 1; ring
  have hF'w_pos : ∀ j : Fin d, (hj : 0 < j.val) →
      F'.mulVec (w j) = w ⟨j.val - 1, by omega⟩ + a j • w ⟨d - 1, by omega⟩ := by
    intro j hj
    dsimp only [F']
    rw [Matrix.add_mulVec, hFw_pos j hj, Matrix.vecMulVec_mulVec, hyw j, hw_last, add_assoc,
      op_smul_eq_smul, ← add_smul]
    congr 2; ring
  -- Eigenvector matrix `E = W_mat * (vandermonde μ)ᵀ`
  let V_mat : Matrix (Fin d) (Fin d) ℂ := (Matrix.vandermonde μ)ᵀ
  have hV_unit : IsUnit V_mat.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun h => hne (hμ h)
  let E : Matrix (Fin d) (Fin d) ℂ := W_mat * V_mat
  have hE_unit : IsUnit E.det := by
    rw [Matrix.det_mul]
    exact hW_unit.mul hV_unit
  have hFE : F' * E = E * diagonal μ := by
    -- Check column by column: `F' *ᵥ e_t = μ t • e_t`
    ext i t
    let et : Fin d → ℂ := ∑ j : Fin d, (μ t) ^ j.val • w j
    have hE_col : (fun r => E r t) = et := by
      ext r
      dsimp only [E, et]
      rw [Matrix.mul_apply]
      simp only [W_mat, V_mat, transpose_apply, vandermonde_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hLHS : (F' * E) i t = (F'.mulVec et) i := by
      rw [← hE_col]; simp [Matrix.mul_apply, mulVec, dotProduct]
    have hRHS : (E * diagonal μ) i t = μ t * et i := by
      rw [Matrix.mul_diagonal, mul_comm]
      exact congrArg (fun x => μ t * x) (congrFun hE_col i)
    rw [hLHS, hRHS]
    have heig : F'.mulVec et = μ t • et := by
      dsimp only [et]
      change toLin' F' (∑ j : Fin d, (μ t) ^ j.val • w j) = _
      rw [map_sum]
      simp_rw [map_smul, toLin'_apply]
      -- Split LHS by `j.val = 0` vs `¬ j.val = 0`
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.val = 0)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val = 0), (μ t) ^ j.val • F'.mulVec (w j) =
          (a ⟨0, by omega⟩ * (μ t) ^ 0) • w ⟨d - 1, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · rw [hF'w0, smul_smul]; congr 1; simp
        · intro j hj hne
          have h0' : j.val = 0 := (Finset.mem_filter.mp hj).2
          exfalso; exact hne (Fin.ext (by dsimp; omega))
        · intro h
          have hmem0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun j : Fin d => j.val = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          exact absurd hmem0 h
      have hpos : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val = 0),
            (μ t) ^ j.val • F'.mulVec (w j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val = 0),
            (μ t) ^ j.val • w ⟨j.val - 1, by omega⟩) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val = 0),
            (a j * (μ t) ^ j.val) • w ⟨d - 1, by omega⟩) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjpos : 0 < j.val := by
          have : ¬ j.val = 0 := (Finset.mem_filter.mp hj).2
          omega
        rw [hF'w_pos j hjpos, smul_add, smul_smul, mul_comm ((μ t) ^ j.val) (a j)]
      rw [h0, hpos]
      -- Combine the `w (d - 1)` coefficients into `(μ t)^d • w (d - 1)` via `hμ_pow t`
      have ha_comb : (a ⟨0, by omega⟩ * (μ t) ^ 0) • w ⟨d - 1, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val = 0),
            (a j * (μ t) ^ j.val) • w ⟨d - 1, by omega⟩ =
          (μ t) ^ d • w ⟨d - 1, by omega⟩ := by
        have h0' : (a ⟨0, by omega⟩ * (μ t) ^ 0) • w ⟨d - 1, by omega⟩ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val = 0),
              (a j * (μ t) ^ j.val) • w ⟨d - 1, by omega⟩ := by
          symm
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
          · intro j hj hne
            have : j.val = 0 := (Finset.mem_filter.mp hj).2
            exfalso; exact hne (Fin.ext (by dsimp; omega))
          · intro h
            have hmem0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun j : Fin d => j.val = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            exact absurd hmem0 h
        rw [h0', Finset.sum_filter_add_sum_filter_not, ← Finset.sum_smul, ← hμ_pow t]
      -- Split RHS `μ t • ∑ j, (μ t)^j • w j` by `j.val < d - 1` vs `¬ j.val < d - 1`
      have hrhs : μ t • ∑ j : Fin d, (μ t) ^ j.val • w j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val = 0),
            (μ t) ^ j.val • w ⟨j.val - 1, by omega⟩) +
          (μ t) ^ d • w ⟨d - 1, by omega⟩ := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← pow_succ']
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.val < d - 1)]
        congr 1
        · refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro j₁ _ j₂ _ h
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
          · intro j hj
            have hne : ¬ j.val = 0 := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            exact Fin.ext (by dsimp; omega)
          · intro j _
            rfl
        · rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
          · rw [show d - 1 + 1 = d by omega]
          · intro j hj hne
            have hge : ¬ j.val < d - 1 := (Finset.mem_filter.mp hj).2
            exfalso; exact hne (Fin.ext (by dsimp; omega))
          · intro h
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) h
      rw [hrhs, ← ha_comb]
      abel
    rw [heig, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, E, hE_unit, ?_⟩
  rw [Matrix.mul_assoc, hFE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hE_unit, Matrix.one_mul]

/-- Controllable block reduction + 5-line Diagonal Sylvester:
for `A = (I_m | 0)` and `B = (B₁₁ | B₁₂)` with `k ≥ 1` and `ker (toLin' B₁₂) = ⊥`,
`PairRankLe A B (m + (m + k) / 2)`. -/
private lemma pairRankLe_full_row_rank_ctrl {m k : ℕ} (hk : 1 ≤ k)
    (B₁₁ : Matrix (Fin m) (Fin m) ℂ) (B₁₂ : Matrix (Fin m) (Fin k) ℂ)
    (hB12_inj : LinearMap.ker (toLin' B₁₂) = ⊥) :
    PairRankLe
      (fun (i : Fin m) (j : Fin (m + k)) => if i.val = j.val then (1 : ℂ) else 0)
      (fun (i : Fin m) (j : Fin (m + k)) =>
        if hj : j.val < m then B₁₁ i ⟨j.val, hj⟩ else B₁₂ i ⟨j.val - m, by omega⟩)
      (m + (m + k) / 2) := by
  classical
  -- Controllable subspace `W = ⨆ j, map (B₁₁^j) (range B₁₂)`
  let W : Submodule ℂ (Fin m → ℂ) :=
    ⨆ j : ℕ, Submodule.map (toLin' (B₁₁ ^ j)) (LinearMap.range (toLin' B₁₂))
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let d := Module.finrank ℂ W
  let m₂ := Module.finrank ℂ W'
  have hdm : d + m₂ = m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  have hk_le_d : k ≤ d := by
    have hle : LinearMap.range (toLin' B₁₂) ≤ W :=
      le_iSup_of_le 0 (by simp [Matrix.toLin'_one])
    have hrk : Module.finrank ℂ (LinearMap.range (toLin' B₁₂)) = k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' B₁₂)
      rw [hB12_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
      exact h1
    rw [← hrk]
    exact Submodule.finrank_mono hle
  have hd_pos : 1 ≤ d := by omega
  -- `W` is `B₁₁`-invariant
  have hW_inv : ∀ x ∈ W, B₁₁.mulVec x ∈ W := by
    intro x hx
    have hle : Submodule.map (toLin' B₁₁) W ≤ W := by
      dsimp only [W]
      rw [Submodule.map_iSup]
      refine iSup_le fun j => ?_
      rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← pow_succ']
      exact le_iSup (fun j => Submodule.map (toLin' (B₁₁ ^ j)) (LinearMap.range (toLin' B₁₂))) (j + 1)
    exact hle ⟨x, hx, rfl⟩
  -- Bases of `W` and `W'`, and change-of-basis matrix `P : m × m`
  let bW : Module.Basis (Fin d) ℂ W := Module.finBasis ℂ W
  let bW' : Module.Basis (Fin m₂) ℂ W' := Module.finBasis ℂ W'
  let e : Fin (d + m₂) ≃ Fin m := finCongr hdm
  let P : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    Fin.addCases (motive := fun _ => Fin m → ℂ)
      (fun a => (bW a : Fin m → ℂ)) (fun b => (bW' b : Fin m → ℂ)) (e.symm j) i
  have hP_unit : IsUnit P.det := by
    refine isUnit_det_of_linearIndependent_cols P ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cW : Fin d → ℂ := fun a => c (e (Fin.castAdd m₂ a))
    let cW' : Fin m₂ → ℂ := fun b => c (e (Fin.natAdd d b))
    let xW : W := ∑ a : Fin d, cW a • bW a
    let xW' : W' := ∑ b : Fin m₂, cW' b • bW' b
    have hsum : (xW : Fin m → ℂ) + (xW' : Fin m → ℂ) = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hreidx : ∑ j : Fin m, c j * P i j =
          ∑ t : Fin (d + m₂), c (e t) * P i (e t) :=
        (Fintype.sum_equiv e (fun t => c (e t) * P i (e t)) (fun j => c j * P i j)
          (fun _ => rfl)).symm
      rw [hreidx, Fin.sum_univ_add] at hi
      simp only [P, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right] at hi
      simpa [xW, xW', cW, cW', Submodule.coe_sum, SetLike.val_smul] using hi
    have hxW_mem : (xW : Fin m → ℂ) ∈ W ⊓ W' := by
      refine ⟨xW.2, ?_⟩
      have : (xW : Fin m → ℂ) = -(xW' : Fin m → ℂ) := eq_neg_of_add_eq_zero_left hsum
      rw [this]; exact W'.neg_mem xW'.2
    rw [hW'.inf_eq_bot] at hxW_mem
    have hxW0 : xW = 0 := Subtype.ext hxW_mem
    have hxW'0 : xW' = 0 := Subtype.ext (by
      have : (xW' : Fin m → ℂ) = -(xW : Fin m → ℂ) := eq_neg_of_add_eq_zero_right hsum
      simpa [hxW0] using this)
    have hcW0 := Fintype.linearIndependent_iff.mp bW.linearIndependent cW hxW0
    have hcW'0 := Fintype.linearIndependent_iff.mp bW'.linearIndependent cW' hxW'0
    intro j
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rw [hj]
    exact Fin.addCases hcW0 hcW'0 (e.symm j)
  -- Block decomposition of `P⁻¹ * B₁₁ * P` and `P⁻¹ * B₁₂`
  let B₁₁' : Matrix (Fin m) (Fin m) ℂ := P⁻¹ * B₁₁ * P
  let B₁₂' : Matrix (Fin m) (Fin k) ℂ := P⁻¹ * B₁₂
  let C₁ : Matrix (Fin d) (Fin d) ℂ := fun a₁ a₂ => B₁₁' (e (Fin.castAdd m₂ a₁)) (e (Fin.castAdd m₂ a₂))
  let C₂ : Matrix (Fin d) (Fin m₂) ℂ := fun a b => B₁₁' (e (Fin.castAdd m₂ a)) (e (Fin.natAdd d b))
  let C₃ : Matrix (Fin m₂) (Fin m₂) ℂ := fun b₁ b₂ => B₁₁' (e (Fin.natAdd d b₁)) (e (Fin.natAdd d b₂))
  let D₁ : Matrix (Fin d) (Fin k) ℂ := fun a q => B₁₂' (e (Fin.castAdd m₂ a)) q
  -- Lower-left block of `B₁₁'` is 0 and lower block of `B₁₂'` is 0
  have hB11'_bot : ∀ (b : Fin m₂) (a : Fin d), B₁₁' (e (Fin.natAdd d b)) (e (Fin.castAdd m₂ a)) = 0 := by
    intro b a
    have hmem : B₁₁.mulVec (bW a : Fin m → ℂ) ∈ W := hW_inv _ (bW a).2
    have hP_col : P.mulVec (Pi.single (e (Fin.castAdd m₂ a)) 1) = (bW a : Fin m → ℂ) := by
      ext i; simp [P, mulVec, dotProduct, Pi.single_apply]
    have hP_inv_W : ∀ x ∈ W, ∀ b' : Fin m₂, (P⁻¹.mulVec x) (e (Fin.natAdd d b')) = 0 := by
      intro x hx b'
      let y : Fin m → ℂ := fun t =>
        Fin.addCases (motive := fun _ => ℂ) (fun a' => bW.repr ⟨x, hx⟩ a') (fun _ => 0) (e.symm t)
      have hPy : P.mulVec y = x := by
        ext i
        simp only [mulVec, dotProduct]
        have hreidx : ∑ t : Fin m, P i t * y t = ∑ t : Fin (d + m₂), P i (e t) * y (e t) :=
          (Fintype.sum_equiv e (fun t => P i (e t) * y (e t)) (fun t => P i t * y t)
            (fun _ => rfl)).symm
        rw [hreidx, Fin.sum_univ_add]
        simp only [P, y, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero]
        have hrepr := congrFun (congrArg Subtype.val (bW.sum_repr ⟨x, hx⟩)) i
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hrepr
        rw [← hrepr]
        refine Finset.sum_congr rfl fun a' _ => mul_comm _ _
      have hy_eq : P⁻¹.mulVec x = y := by
        rw [← hPy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, one_mulVec]
      rw [hy_eq]
      simp [y]
    have hcol : B₁₁' (e (Fin.natAdd d b)) (e (Fin.castAdd m₂ a)) =
        (P⁻¹.mulVec (B₁₁.mulVec (bW a : Fin m → ℂ))) (e (Fin.natAdd d b)) := by
      have h1 : B₁₁'.mulVec (Pi.single (e (Fin.castAdd m₂ a)) 1) =
          P⁻¹.mulVec (B₁₁.mulVec (bW a : Fin m → ℂ)) := by
        dsimp only [B₁₁']
        rw [← hP_col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 := congrFun h1 (e (Fin.natAdd d b))
      simpa [mulVec, dotProduct, Pi.single_apply] using h2
    rw [hcol]
    exact hP_inv_W _ hmem b
  have hB12'_bot : ∀ (b : Fin m₂) (q : Fin k), B₁₂' (e (Fin.natAdd d b)) q = 0 := by
    intro b q
    have hmem : B₁₂.mulVec (Pi.single q 1) ∈ W := by
      have hle : LinearMap.range (toLin' B₁₂) ≤ W :=
        le_iSup_of_le 0 (by simp [Matrix.toLin'_one])
      exact hle ⟨Pi.single q 1, rfl⟩
    let y : Fin m → ℂ := fun t =>
      Fin.addCases (motive := fun _ => ℂ) (fun a' => bW.repr ⟨B₁₂.mulVec (Pi.single q 1), hmem⟩ a')
        (fun _ => 0) (e.symm t)
    have hPy : P.mulVec y = B₁₂.mulVec (Pi.single q 1) := by
      ext i
      simp only [mulVec, dotProduct]
      have hreidx : ∑ t : Fin m, P i t * y t = ∑ t : Fin (d + m₂), P i (e t) * y (e t) :=
        (Fintype.sum_equiv e (fun t => P i (e t) * y (e t)) (fun t => P i t * y t)
          (fun _ => rfl)).symm
      rw [hreidx, Fin.sum_univ_add]
      simp only [P, y, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, mul_zero,
        Finset.sum_const_zero, add_zero]
      have hrepr := congrFun (congrArg Subtype.val (bW.sum_repr ⟨B₁₂.mulVec (Pi.single q 1), hmem⟩)) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mulVec, dotProduct] at hrepr
      rw [← hrepr]
      refine Finset.sum_congr rfl fun a' _ => mul_comm _ _
    have hy_eq : P⁻¹.mulVec (B₁₂.mulVec (Pi.single q 1)) = y := by
      rw [← hPy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, one_mulVec]
    have hcol : B₁₂' (e (Fin.natAdd d b)) q =
        (P⁻¹.mulVec (B₁₂.mulVec (Pi.single q 1))) (e (Fin.natAdd d b)) := by
      have h1 : B₁₂'.mulVec (Pi.single q 1) = P⁻¹.mulVec (B₁₂.mulVec (Pi.single q 1)) := by
        dsimp only [B₁₂']; rw [Matrix.mulVec_mulVec]
      have h2 := congrFun h1 (e (Fin.natAdd d b))
      simpa [mulVec, dotProduct, Pi.single_apply] using h2
    rw [hcol, hy_eq]
    simp [y]
  -- `(C₁, D₁)` is controllable on `Fin d → ℂ`
  have hC1D1_ctrl : ⨆ j : ℕ, Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁)) = ⊤ := by
    -- Helper: lift `z : Fin d → ℂ` to `Fin m → ℂ` via `bW`
    let liftW : (Fin d → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun z => ∑ a : Fin d, z a • (bW a : Fin m → ℂ)
        map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by ext i; simp [Finset.mul_sum, mul_assoc] }
    have hlift_B11 : ∀ z : Fin d → ℂ, B₁₁.mulVec (liftW z) = liftW (C₁.mulVec z) := by
      intro z
      let zpad : Fin m → ℂ := fun t =>
        Fin.addCases (motive := fun _ => ℂ) z (fun _ => 0) (e.symm t)
      have hPz : P.mulVec zpad = liftW z := by
        ext i
        simp only [mulVec, dotProduct, liftW, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        have hreidx : ∑ t : Fin m, P i t * zpad t = ∑ t : Fin (d + m₂), P i (e t) * zpad (e t) :=
          (Fintype.sum_equiv e (fun t => P i (e t) * zpad (e t)) (fun t => P i t * zpad t)
            (fun _ => rfl)).symm
        rw [hreidx, Fin.sum_univ_add]
        simp only [P, zpad, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hB11'z : B₁₁'.mulVec zpad = fun t =>
          Fin.addCases (motive := fun _ => ℂ) (C₁.mulVec z) (fun _ => 0) (e.symm t) := by
        ext t
        have ht : t = e (e.symm t) := (e.apply_symm_apply t).symm
        rw [ht]
        simp only [mulVec, dotProduct]
        have hreidx : ∑ s : Fin m, B₁₁' (e (e.symm t)) s * zpad s =
            ∑ s : Fin (d + m₂), B₁₁' (e (e.symm t)) (e s) * zpad (e s) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        rw [hreidx, Fin.sum_univ_add]
        simp only [zpad, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) (e.symm t)
        · simp [C₁, mulVec, dotProduct]
        · simp only [Fin.addCases_right]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hB11'_bot b a, zero_mul]
      have h1 : B₁₁.mulVec (liftW z) = P.mulVec (B₁₁'.mulVec zpad) := by
        rw [← hPz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hPB : P * B₁₁' = B₁₁ * P := by
          dsimp only [B₁₁']
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
        rw [hPB]
      rw [h1, hB11'z]
      ext i
      simp only [mulVec, dotProduct, liftW, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hreidx : ∑ t : Fin m, P i t * Fin.addCases (motive := fun _ => ℂ) (C₁.mulVec z) (fun _ => 0) (e.symm t) =
          ∑ t : Fin (d + m₂), P i (e t) * Fin.addCases (motive := fun _ => ℂ) (C₁.mulVec z) (fun _ => 0) t :=
        (Fintype.sum_equiv e _ _ (fun t => by simp)).symm
      rw [hreidx, Fin.sum_univ_add]
      simp only [P, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, mul_zero,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hlift_B11_pow : ∀ j : ℕ, ∀ z : Fin d → ℂ,
        (B₁₁ ^ j).mulVec (liftW z) = liftW ((C₁ ^ j).mulVec z) := by
      intro j
      induction j with
      | zero => intro z; simp
      | succ j ih =>
        intro z
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih z, hlift_B11, Matrix.mulVec_mulVec, ← pow_succ']
    have hlift_B12 : ∀ u : Fin k → ℂ, B₁₂.mulVec u = liftW (D₁.mulVec u) := by
      intro u
      have h1 : B₁₂.mulVec u = P.mulVec (B₁₂'.mulVec u) := by
        dsimp only [B₁₂']
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit,
          Matrix.one_mul]
      rw [h1]
      ext i
      simp only [mulVec, dotProduct, liftW, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hreidx : ∑ t : Fin m, P i t * (∑ q : Fin k, B₁₂' t q * u q) =
          ∑ t : Fin (d + m₂), P i (e t) * (∑ q : Fin k, B₁₂' (e t) q * u q) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hreidx, Fin.sum_univ_add]
      simp only [P, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
      have hbot0 : ∑ b : Fin m₂, (bW' b : Fin m → ℂ) i * (∑ q : Fin k, B₁₂' (e (Fin.natAdd d b)) q * u q) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have h0 : ∑ q : Fin k, B₁₂' (e (Fin.natAdd d b)) q * u q = 0 :=
          Finset.sum_eq_zero fun q _ => by rw [hB12'_bot b q, zero_mul]
        rw [h0, mul_zero]
      rw [hbot0, add_zero]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    -- Now show every `z : Fin d → ℂ` lies in `⨆ j, map (C₁^j) (range D₁)`
    let S_ctrl : Submodule ℂ (Fin d → ℂ) :=
      ⨆ j : ℕ, Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁))
    have hlift_inj : Function.Injective liftW := by
      intro z₁ z₂ h
      have h0 : (∑ a : Fin d, (z₁ a - z₂ a) • bW a : W) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp only [SetLike.val_smul, sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr h
      ext a
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bW.linearIndependent _ h0 a)
    have hW_le : W ≤ Submodule.map liftW S_ctrl := by
      dsimp only [W]
      refine iSup_le fun j => ?_
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨(C₁ ^ j).mulVec (D₁.mulVec u), ?_, ?_⟩
      · exact le_iSup (fun j => Submodule.map (toLin' (C₁ ^ j)) (LinearMap.range (toLin' D₁))) j
          ⟨D₁.mulVec u, ⟨u, rfl⟩, rfl⟩
      · rw [← hlift_B11_pow j, ← hlift_B12 u]; rfl
    apply Submodule.eq_top_of_finrank_eq
    have h1 : d ≤ Module.finrank ℂ (Submodule.map liftW S_ctrl) := Submodule.finrank_mono hW_le
    have h2 : Module.finrank ℂ (Submodule.map liftW S_ctrl) = Module.finrank ℂ S_ctrl :=
      (Submodule.equivMapOfInjective liftW hlift_inj S_ctrl).finrank_eq.symm
    have h3 : Module.finrank ℂ S_ctrl ≤ d := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le S_ctrl
    rw [Module.finrank_fin_fun]
    change Module.finrank ℂ S_ctrl = d
    omega
  -- Apply Heymann + Single-Input Pole Placement to `(C₁, D₁)` avoiding roots of `C₃.charpoly`
  obtain ⟨j₀, K, hK_li⟩ := heymann_single_input hd_pos C₁ D₁ hC1D1_ctrl
  let S_roots : Finset ℂ := C₃.charpoly.roots.toFinset
  let M_rad : ℕ := S_roots.sup (fun z => Nat.ceil ‖z‖) + 1
  let μ : Fin d → ℂ := fun t => ((M_rad + t.val : ℕ) : ℂ)
  have hμ_inj : Function.Injective μ := by
    intro t₁ t₂ h
    have hnat : M_rad + t₁.val = M_rad + t₂.val := Nat.cast_injective h
    exact Fin.ext (by omega)
  have hμ_avoid : ∀ t : Fin d, IsUnit (μ t • (1 : Matrix (Fin m₂) (Fin m₂) ℂ) - C₃).det := by
    intro t
    rw [isUnit_iff_ne_zero]
    have heval : (μ t • (1 : Matrix (Fin m₂) (Fin m₂) ℂ) - C₃).det = C₃.charpoly.eval (μ t) := by
      rw [Matrix.eval_charpoly]
      congr 1; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [heval]
    intro hroot
    have hne0 : C₃.charpoly ≠ 0 := (Matrix.charpoly_monic C₃).ne_zero
    have hmem : μ t ∈ S_roots := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
      exact hroot
    have hle : Nat.ceil ‖μ t‖ ≤ S_roots.sup (fun z => Nat.ceil ‖z‖) :=
      Finset.le_sup (f := fun z => Nat.ceil ‖z‖) hmem
    have hnorm : ‖μ t‖ = ((M_rad + t.val : ℕ) : ℝ) := by
      dsimp only [μ]
      exact Complex.norm_natCast (M_rad + t.val)
    have hceil : Nat.ceil ‖μ t‖ = M_rad + t.val := by
      rw [hnorm]; exact Nat.ceil_natCast (M_rad + t.val)
    omega
  obtain ⟨y, E, hE_unit, hFE_diag⟩ :=
    single_input_pole_placement hd_pos (C₁ + D₁ * K) (D₁.mulVec (Pi.single j₀ 1)) hK_li μ hμ_inj
  -- Combine feedback: `X₁ = K + vecMulVec (Pi.single j₀ 1) y` satisfies `E⁻¹ * (C₁ + D₁ * X₁) * E = diagonal μ`
  let X₁ : Matrix (Fin k) (Fin d) ℂ := K + vecMulVec (Pi.single j₀ 1) y
  have hCX : C₁ + D₁ * X₁ = (C₁ + D₁ * K) + vecMulVec (D₁.mulVec (Pi.single j₀ 1)) y := by
    dsimp only [X₁]
    rw [Matrix.mul_add, ← add_assoc]
    congr 1
    have h1 := mul_vecMulVec_mul D₁ (1 : Matrix (Fin d) (Fin d) ℂ) (Pi.single j₀ 1) y
    simpa [Matrix.mul_one, transpose_one, one_mulVec] using h1
  -- Diagonal Sylvester: solve `diagonal μ * Y - Y * C₃ = -(E⁻¹ * C₂)` row by row
  let C₂' : Matrix (Fin d) (Fin m₂) ℂ := E⁻¹ * C₂
  let Y : Matrix (Fin d) (Fin m₂) ℂ := fun a =>
    -(C₂' a) ᵥ* (μ a • (1 : Matrix (Fin m₂) (Fin m₂) ℂ) - C₃)⁻¹
  have hSylv : diagonal μ * Y - Y * C₃ = -C₂' := by
    ext a b
    have hrow : Y a ᵥ* (μ a • (1 : Matrix (Fin m₂) (Fin m₂) ℂ) - C₃) = -(C₂' a) := by
      dsimp only [Y]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hμ_avoid a), Matrix.vecMul_one]
    have hrow_b := congrFun hrow b
    rw [Pi.neg_apply] at hrow_b
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.neg_apply, ← hrow_b]
    simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]; rw [mul_comm]
    · intro c _ hc; simp only [hc, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Assemble the full similarity `S = P * blockDiag(E, I_{m₂}) * blockUpper(I_d, Y, 0, I_{m₂})`
  -- and column operation `Q_X` adding `X₁` from the last `k` columns into the first `d` columns (in `P`-coords).
  -- Actually even simpler: build the transformed `(A_final, B_final)` directly and multiply on the left by `S`
  -- and on the right by `Q_total`, where `S * A_final * Q_total = A` and `S * B_final * Q_total = B`!
  let R₁ : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun a => Fin.addCases (motive := fun _ => ℂ) (fun a' => E a a') (fun b' => (E * Y) a b') (e.symm j))
      (fun b => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun b' => if b = b' then 1 else 0) (e.symm j))
      (e.symm i)
  let R₁_inv : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun a => Fin.addCases (motive := fun _ => ℂ) (fun a' => E⁻¹ a a') (fun b' => -(Y a b')) (e.symm j))
      (fun b => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun b' => if b = b' then 1 else 0) (e.symm j))
      (e.symm i)
  have hR₁_mul : R₁ * R₁_inv = 1 := by
    ext i j
    have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rw [hi, hj, Matrix.mul_apply, Matrix.one_apply]
    simp only [e.injective.eq_iff]
    have hreidx : ∑ t : Fin m, R₁ (e (e.symm i)) t * R₁_inv t (e (e.symm j)) =
        ∑ t : Fin (d + m₂), R₁ (e (e.symm i)) (e t) * R₁_inv (e t) (e (e.symm j)) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [hreidx, Fin.sum_univ_add]
    refine Fin.addCases (fun a => Fin.addCases (fun a' => ?_) (fun b' => ?_) (e.symm j))
      (fun b => Fin.addCases (fun a' => ?_) (fun b' => ?_) (e.symm j)) (e.symm i)
    · simp only [R₁, R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
        mul_zero, Finset.sum_const_zero, add_zero]
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv E hE_unit) a) a'
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    · simp only [R₁, R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
      have h1 : ∑ x : Fin d, E a x * -Y x b' = -(E * Y) a b' := by
        simp [Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib]
      have h2 : ∑ x : Fin m₂, (E * Y) a x * (if x = b' then (1 : ℂ) else 0) = (E * Y) a b' := by
        rw [Finset.sum_eq_single b']
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, neg_add_cancel]
      simp [Fin.ext_iff]; omega
    · simp [R₁, R₁_inv, Fin.ext_iff]; omega
    · simp only [R₁, R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single b]
      · simp [Fin.ext_iff]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Define the final pair `(A_fin, B_fin)` of size `m × (m + k)`
  let D₁' : Matrix (Fin d) (Fin k) ℂ := E⁻¹ * D₁
  let A_fin : Matrix (Fin m) (Fin (m + k)) ℂ :=
    fun i j => if i.val = j.val then 1 else 0
  let B_fin : Matrix (Fin m) (Fin (m + k)) ℂ := fun i j =>
    if hj : j.val < m then
      Fin.addCases (motive := fun _ => ℂ)
        (fun a => Fin.addCases (motive := fun _ => ℂ)
          (fun a' => if a = a' then μ a else 0) (fun _ => 0) (e.symm ⟨j.val, hj⟩))
        (fun b => Fin.addCases (motive := fun _ => ℂ)
          (fun _ => 0) (fun b' => C₃ b b') (e.symm ⟨j.val, hj⟩))
        (e.symm i)
    else
      Fin.addCases (motive := fun _ => ℂ)
        (fun a => D₁' a ⟨j.val - m, by omega⟩) (fun _ => 0) (e.symm i)
  -- Bound `PairRankLe A_fin B_fin (d + k + (m₂ + m₂ / 2))`
  have hfin_rank : PairRankLe A_fin B_fin (d + k + (m₂ + m₂ / 2)) := by
    -- Split `(A_fin, B_fin)` into 3 pieces:
    -- Piece 1: top `d` diagonal `(I_d | 0 | 0, diag μ | 0 | 0)` of rank `d`
    -- Piece 2: top `d` last `k` cols `(0 | 0 | 0, 0 | 0 | D₁')` of rank `k`
    -- Piece 3: bottom `m₂` square `(0 | I_{m₂} | 0, 0 | C₃ | 0)` of rank `m₂ + m₂ / 2`
    let incD_L : Matrix (Fin m) (Fin d) ℂ := fun i a => if i = e (Fin.castAdd m₂ a) then 1 else 0
    let incD_R : Matrix (Fin d) (Fin (m + k)) ℂ := fun a j =>
      if j.val = (e (Fin.castAdd m₂ a)).val then 1 else 0
    have hP1 : PairRankLe (incD_L * (1 : Matrix (Fin d) (Fin d) ℂ) * incD_R)
        (incD_L * diagonal μ * incD_R) d :=
      pairRankLe_mul incD_L incD_R (pairRankLe_diagonal μ)
    let B_P2 : Matrix (Fin m) (Fin (m + k)) ℂ := fun i j =>
      if hj : j.val < m then 0
      else Fin.addCases (motive := fun _ => ℂ)
        (fun a => D₁' a ⟨j.val - m, by omega⟩) (fun _ => 0) (e.symm i)
    have hP2 : PairRankLe (0 : Matrix (Fin m) (Fin (m + k)) ℂ) B_P2 k := by
      refine ⟨fun q i => Fin.addCases (motive := fun _ => ℂ) (fun a => D₁' a q) (fun _ => 0) (e.symm i),
        fun q j => if j.val = m + q.val then (1 : ℂ) else 0,
        fun _ => 0, fun _ => 1, by simp, ?_⟩
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, one_mul, B_P2]
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceDIte]
        refine (Finset.sum_eq_zero fun q _ => ?_).symm
        have hne : j.val ≠ m + q.val := by omega
        simp [hne]
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨j.val - m, by omega⟩ : Fin k)]
        · have heq : j.val = m + (j.val - m) := by omega
          simp only [← heq, ↓reduceIte, mul_one]
        · intro q _ hq
          have hne : j.val ≠ m + q.val := fun h => hq (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    let incM2_L : Matrix (Fin m) (Fin m₂) ℂ := fun i b => if i = e (Fin.natAdd d b) then 1 else 0
    let incM2_R : Matrix (Fin m₂) (Fin (m + k)) ℂ := fun b j =>
      if j.val = (e (Fin.natAdd d b)).val then 1 else 0
    have hP3 : PairRankLe (incM2_L * (1 : Matrix (Fin m₂) (Fin m₂) ℂ) * incM2_R)
        (incM2_L * C₃ * incM2_R) (m₂ + m₂ / 2) :=
      pairRankLe_mul incM2_L incM2_R (pairRankLe_id_square m₂ C₃)
    have htot := pairRankLe_add (pairRankLe_add hP1 hP2) hP3
    have hA_eq : incD_L * (1 : Matrix (Fin d) (Fin d) ℂ) * incD_R + 0 +
        incM2_L * (1 : Matrix (Fin m₂) (Fin m₂) ℂ) * incM2_R = A_fin := by
      ext i j
      rw [add_zero, Matrix.mul_one, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mul_apply]
      have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
      rw [hi]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) (e.symm i)
      · have h1 : ∑ x : Fin d, incD_L (e (Fin.castAdd m₂ a)) x * incD_R x j =
            if (e (Fin.castAdd m₂ a)).val = j.val then 1 else 0 := by
          rw [Finset.sum_eq_single a]
          · simp [incD_L, incD_R, eq_comm]
          · intro x _ hx; simp [incD_L, e.injective.eq_iff, hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ x : Fin m₂, incM2_L (e (Fin.castAdd m₂ a)) x * incM2_R x j = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : e (Fin.castAdd m₂ a) ≠ e (Fin.natAdd d x) := by
            intro h; have := congrArg Fin.val (e.injective h); simp at this; omega
          simp [incM2_L, hne]
        rw [h1, h2, add_zero]
      · have h1 : ∑ x : Fin d, incD_L (e (Fin.natAdd d b)) x * incD_R x j = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : e (Fin.natAdd d b) ≠ e (Fin.castAdd m₂ x) := by
            intro h; have := congrArg Fin.val (e.injective h); simp at this; omega
          simp [incD_L, hne]
        have h2 : ∑ x : Fin m₂, incM2_L (e (Fin.natAdd d b)) x * incM2_R x j =
            if (e (Fin.natAdd d b)).val = j.val then 1 else 0 := by
          rw [Finset.sum_eq_single b]
          · simp [incM2_L, incM2_R, eq_comm]
          · intro x _ hx; simp [incM2_L, e.injective.eq_iff, hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, zero_add]
    have hB_eq : incD_L * diagonal μ * incD_R + B_P2 + incM2_L * C₃ * incM2_R = B_fin := by
      ext i j
      rw [Matrix.add_apply, Matrix.add_apply]
      have h1 : (incD_L * diagonal μ * incD_R) i j =
          if hj : j.val < m then
            Fin.addCases (motive := fun _ => ℂ)
              (fun a => Fin.addCases (motive := fun _ => ℂ)
                (fun a' => if a = a' then μ a else 0) (fun _ => 0) (e.symm ⟨j.val, hj⟩))
              (fun _ => 0) (e.symm i)
          else 0 := by
        rw [Matrix.mul_apply]
        have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
        rw [hi]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) (e.symm i)
        · rw [Finset.sum_eq_single a]
          · rw [Matrix.mul_apply, Finset.sum_eq_single a]
            · simp only [incD_L, ↓reduceIte, diagonal_apply_eq, one_mul, incD_R,
                Fin.addCases_left]
              by_cases hj : j.val < m
              · simp only [hj, ↓reduceDIte]
                generalize hu : e.symm ⟨j.val, hj⟩ = u
                have hval : j.val = (e u).val := by
                  have h1 := congrArg (Fin.val : Fin m → ℕ) (e.apply_symm_apply ⟨j.val, hj⟩)
                  rw [hu] at h1; exact h1.symm
                rw [hval]
                refine Fin.addCases (fun a' => ?_) (fun b' => ?_) u
                · simp only [Fin.addCases_left]
                  by_cases ha : a = a'
                  · subst ha; simp
                  · have hne : (e (Fin.castAdd m₂ a')).val ≠ (e (Fin.castAdd m₂ a)).val := by
                      intro h; exact ha (by
                        have := e.injective (Fin.ext h); exact Fin.ext (by
                          have := congrArg Fin.val this; simpa using this.symm))
                    simp [ha, hne]
                · simp only [Fin.addCases_right]
                  have hne : (e (Fin.natAdd d b')).val ≠ (e (Fin.castAdd m₂ a)).val := by
                    intro h; have := congrArg Fin.val (e.injective (Fin.ext h)); simp at this; omega
                  simp [hne]
              · simp only [hj, ↓reduceDIte]
                have hne : j.val ≠ (e (Fin.castAdd m₂ a)).val := by omega
                simp [hne]
            · intro x _ hx; simp [diagonal_apply_ne _ hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            rw [Matrix.mul_apply]
            have h0 : ∑ y : Fin d, incD_L (e (Fin.castAdd m₂ a)) y * diagonal μ y x = 0 := by
              refine Finset.sum_eq_zero fun y _ => ?_
              by_cases hya : y = a
              · subst hya; simp [diagonal_apply_ne _ hx.symm]
              · simp [incD_L, e.injective.eq_iff, Ne.symm hya]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : ∑ x : Fin d, (incD_L * diagonal μ) (e (Fin.natAdd d b)) x * incD_R x j = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [Matrix.mul_apply]
            have h0' : ∑ y : Fin d, incD_L (e (Fin.natAdd d b)) y * diagonal μ y x = 0 := by
              refine Finset.sum_eq_zero fun y _ => ?_
              have hne : e (Fin.natAdd d b) ≠ e (Fin.castAdd m₂ y) := by
                intro h; have := congrArg Fin.val (e.injective h); simp at this; omega
              simp [incD_L, hne]
            rw [h0', zero_mul]
          rw [h0]; by_cases hj : j.val < m <;> simp [hj]
      have h3 : (incM2_L * C₃ * incM2_R) i j =
          if hj : j.val < m then
            Fin.addCases (motive := fun _ => ℂ)
              (fun _ => 0)
              (fun b => Fin.addCases (motive := fun _ => ℂ)
                (fun _ => 0) (fun b' => C₃ b b') (e.symm ⟨j.val, hj⟩))
              (e.symm i)
          else 0 := by
        rw [Matrix.mul_apply]
        have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
        rw [hi]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) (e.symm i)
        · have h0 : ∑ x : Fin m₂, (incM2_L * C₃) (e (Fin.castAdd m₂ a)) x * incM2_R x j = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [Matrix.mul_apply]
            have h0' : ∑ y : Fin m₂, incM2_L (e (Fin.castAdd m₂ a)) y * C₃ y x = 0 := by
              refine Finset.sum_eq_zero fun y _ => ?_
              have hne : e (Fin.castAdd m₂ a) ≠ e (Fin.natAdd d y) := by
                intro h; have := congrArg Fin.val (e.injective h); simp at this; omega
              simp [incM2_L, hne]
            rw [h0', zero_mul]
          rw [h0]; by_cases hj : j.val < m <;> simp [hj]
        · have hrow : ∀ x : Fin m₂, (incM2_L * C₃) (e (Fin.natAdd d b)) x = C₃ b x := by
            intro x
            rw [Matrix.mul_apply, Finset.sum_eq_single b]
            · simp [incM2_L]
            · intro y _ hy; simp [incM2_L, e.injective.eq_iff, hy.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hrow]
          by_cases hj : j.val < m
          · simp only [hj, ↓reduceDIte, Fin.addCases_right]
            generalize hu : e.symm ⟨j.val, hj⟩ = u
            have hval : j.val = (e u).val := by
              have h1 := congrArg (Fin.val : Fin m → ℕ) (e.apply_symm_apply ⟨j.val, hj⟩)
              rw [hu] at h1; exact h1.symm
            refine Fin.addCases (motive := fun w => j.val = (e w).val →
                ∑ x : Fin m₂, C₃ b x * incM2_R x j =
                  Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun b' => C₃ b b') w)
              (fun a' hval' => ?_) (fun b' hval' => ?_) u hval
            · simp only [Fin.addCases_left]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne : j.val ≠ (e (Fin.natAdd d x)).val := by
                rw [hval']
                intro h; have := congrArg Fin.val (e.injective (Fin.ext h)); simp at this; omega
              simp [incM2_R, hne]
            · simp only [Fin.addCases_right]
              rw [Finset.sum_eq_single b']
              · simp [incM2_R, hval']
              · intro x _ hx
                have hne : j.val ≠ (e (Fin.natAdd d x)).val := by
                  rw [hval']
                  intro h; exact hx (by
                    have := e.injective (Fin.ext h); exact Fin.ext (by
                      have := congrArg Fin.val this; simp at this; omega))
                simp [incM2_R, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hne : j.val ≠ (e (Fin.natAdd d x)).val := by omega
            simp [incM2_R, hne]
      rw [h1, h3]
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceDIte, B_P2, B_fin, add_zero]
        refine Fin.addCases (fun a => by simp) (fun b => by simp) (e.symm i)
      · simp [hj, B_P2, B_fin]
    rwa [hA_eq, hB_eq] at htot
  -- Now transform `(A_fin, B_fin)` back to `(A, B)` via `S = P * R₁` on the left and `Q_tot` on the right!
  -- Specifically, `Q_tot : (m + k) × (m + k)` is `[[R₁_inv * P⁻¹, 0], [-X_full * P⁻¹, I_k]]`
  let X_pad : Matrix (Fin k) (Fin m) ℂ := fun q j =>
    Fin.addCases (motive := fun _ => ℂ) (fun a => X₁ q a) (fun _ => 0) (e.symm j)
  let S_L : Matrix (Fin m) (Fin m) ℂ := P * R₁
  let Q_R : Matrix (Fin (m + k)) (Fin (m + k)) ℂ := fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then (R₁_inv * P⁻¹) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < m then (-(X_pad * P⁻¹)) ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
      else if i.val = j.val then 1 else 0
  have hfinal := pairRankLe_mul S_L Q_R hfin_rank
  have hA_back : S_L * A_fin * Q_R =
      (fun (i : Fin m) (j : Fin (m + k)) => if i.val = j.val then (1 : ℂ) else 0) := by
    ext i j
    rw [Matrix.mul_apply]
    have hSA : ∀ t : Fin (m + k), (S_L * A_fin) i t =
        if ht : t.val < m then S_L i ⟨t.val, ht⟩ else 0 := by
      intro t
      rw [Matrix.mul_apply]
      by_cases ht : t.val < m
      · rw [Finset.sum_eq_single (⟨t.val, ht⟩ : Fin m)]
        · simp [A_fin, ht]
        · intro x _ hx; simp [A_fin, show x.val ≠ t.val from fun h => hx (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ht, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [A_fin, show x.val ≠ t.val by omega]
    simp_rw [hSA]
    by_cases hj : j.val < m
    · have hsum_m : ∑ t : Fin (m + k), (if ht : t.val < m then S_L i ⟨t.val, ht⟩ else 0) * Q_R t j =
          ∑ t : Fin m, S_L i t * (R₁_inv * P⁻¹) t ⟨j.val, hj⟩ := by
        rw [Fin.sum_univ_add]
        have hright : ∑ t : Fin k,
            (if ht : (Fin.natAdd m t).val < m then S_L i ⟨(Fin.natAdd m t).val, ht⟩ else 0) *
              Q_R (Fin.natAdd m t) j = 0 := by
          refine Finset.sum_eq_zero fun t _ => by simp
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun t _ => by simp [Q_R, hj]
      rw [hsum_m, ← Matrix.mul_apply]
      have hSR : S_L * (R₁_inv * P⁻¹) = 1 := by
        dsimp only [S_L]
        calc P * R₁ * (R₁_inv * P⁻¹)
            = P * (R₁ * R₁_inv) * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * 1 * P⁻¹ := by rw [hR₁_mul]
          _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hP_unit]
      rw [hSR, Matrix.one_apply]
      simp [Fin.ext_iff]
    · have h0 : ∑ t : Fin (m + k), (if ht : t.val < m then S_L i ⟨t.val, ht⟩ else 0) * Q_R t j = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t.val < m
        · simp [Q_R, ht, hj]
        · simp [ht]
      rw [h0]
      have hne : i.val ≠ j.val := by omega
      simp [hne]
  have hB_back : S_L * B_fin * Q_R =
      (fun (i : Fin m) (j : Fin (m + k)) =>
        if hj : j.val < m then B₁₁ i ⟨j.val, hj⟩ else B₁₂ i ⟨j.val - m, by omega⟩) := by
    -- Compute `R₁ * B_fin_left * R₁_inv - R₁ * B_fin_right * X_pad = B₁₁'` and `R₁ * B_fin_right = B₁₂'`
    let B_fin_L : Matrix (Fin m) (Fin m) ℂ := fun i j => B_fin i ⟨j.val, by omega⟩
    let B_fin_R : Matrix (Fin m) (Fin k) ℂ := fun i q => B_fin i ⟨m + q.val, by omega⟩
    have hRB_R : R₁ * B_fin_R = B₁₂' := by
      ext i q
      have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
      rw [hi, Matrix.mul_apply]
      have hreidx : ∑ t : Fin m, R₁ (e (e.symm i)) t * B_fin_R t q =
          ∑ t : Fin (d + m₂), R₁ (e (e.symm i)) (e t) * B_fin_R (e t) q :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hreidx, Fin.sum_univ_add]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) (e.symm i)
      · simp only [R₁, B_fin_R, B_fin, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
          show ¬ (m + q.val < m) by omega, ↓reduceDIte, mul_zero, Finset.sum_const_zero, add_zero]
        have hqsub : (⟨m + q.val - m, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        simp_rw [hqsub]
        have hED : (E * D₁') a q = D₁ a q := by
          dsimp only [D₁']
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mul]
        simpa [Matrix.mul_apply, D₁] using hED
      · simp only [R₁, B_fin_R, B_fin, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
          show ¬ (m + q.val < m) by omega, ↓reduceDIte, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero]
        exact (hB12'_bot b q).symm
    have hRB_L : R₁ * B_fin_L * R₁_inv - B₁₂' * X_pad = B₁₁' := by
      -- Equivalently, `R₁ * B_fin_L * R₁_inv = B₁₁' + B₁₂' * X_pad`
      apply sub_eq_iff_eq_add.mpr
      ext i j
      have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
      have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
      rw [hi, hj]
      -- First compute `(R₁ * B_fin_L) (e (e.symm i)) (e t)`
      have hRBL_entry : ∀ (u v : Fin (d + m₂)), (R₁ * B_fin_L) (e u) (e v) =
          Fin.addCases (motive := fun _ => ℂ)
            (fun a => Fin.addCases (motive := fun _ => ℂ)
              (fun a' => (E * diagonal μ) a a') (fun b' => (E * Y * C₃) a b') v)
            (fun b => Fin.addCases (motive := fun _ => ℂ)
              (fun _ => 0) (fun b' => C₃ b b') v) u := by
        intro u v
        rw [Matrix.mul_apply]
        have hreidx : ∑ t : Fin m, R₁ (e u) t * B_fin_L t (e v) =
            ∑ t : Fin (d + m₂), R₁ (e u) (e t) * B_fin_L (e t) (e v) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        rw [hreidx, Fin.sum_univ_add]
        refine Fin.addCases (fun a => Fin.addCases (fun a' => ?_) (fun b' => ?_) v)
          (fun b => Fin.addCases (fun a' => ?_) (fun b' => ?_) v) u
        · simp only [R₁, B_fin_L, B_fin, Fin.isLt, ↓reduceDIte, Equiv.symm_apply_apply,
            Fin.addCases_left, Fin.addCases_right]
          rw [Finset.sum_eq_single a']
          · simp [Matrix.mul_diagonal]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [R₁, B_fin_L, B_fin, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
            Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_add]
          rfl
        · simp [R₁, B_fin_L, B_fin]
        · simp only [R₁, B_fin_L, B_fin, Fin.isLt, ↓reduceDIte, Equiv.symm_apply_apply,
            Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.mul_apply, Matrix.add_apply]
      have hreidx : ∑ t : Fin m, (R₁ * B_fin_L) (e (e.symm i)) t * R₁_inv t (e (e.symm j)) =
          ∑ t : Fin (d + m₂), (R₁ * B_fin_L) (e (e.symm i)) (e t) * R₁_inv (e t) (e (e.symm j)) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hreidx, Fin.sum_univ_add]
      refine Fin.addCases (fun a => Fin.addCases (fun a' => ?_) (fun b' => ?_) (e.symm j))
        (fun b => Fin.addCases (fun a' => ?_) (fun b' => ?_) (e.symm j)) (e.symm i)
      · simp_rw [hRBL_entry]
        simp only [R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
          mul_zero, Finset.sum_const_zero, add_zero]
        have hLHS_eq : ∑ x : Fin d, (E * diagonal μ) a x * E⁻¹ x a' =
            (E * diagonal μ * E⁻¹) a a' := rfl
        have hdiag_back : E * diagonal μ * E⁻¹ = C₁ + D₁ * X₁ := by
          rw [← hFE_diag, ← hCX]
          calc E * (E⁻¹ * (C₁ + D₁ * X₁) * E) * E⁻¹
              = (E * E⁻¹) * (C₁ + D₁ * X₁) * (E * E⁻¹) := by simp only [Matrix.mul_assoc]
            _ = C₁ + D₁ * X₁ := by rw [Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mul, Matrix.mul_one]
        rw [hLHS_eq, hdiag_back, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        congr 1
        · refine Finset.sum_congr rfl fun q _ => ?_
          simp [D₁, X_pad]
      · simp_rw [hRBL_entry]
        simp only [R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∑ x : Fin d, (E * diagonal μ) a x * -Y x b' = -(E * (diagonal μ * Y)) a b' := by
          have hassoc : (E * diagonal μ * Y) a b' = (E * (diagonal μ * Y)) a b' := by
            rw [Matrix.mul_assoc]
          rw [← hassoc]
          simp [Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib]
        have h2 : ∑ x : Fin m₂, (E * Y * C₃) a x * (if x = b' then (1 : ℂ) else 0) =
            (E * (Y * C₃)) a b' := by
          rw [Finset.sum_eq_single b']
          · simp [Matrix.mul_assoc]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h3 : (B₁₂' * X_pad) (e (Fin.castAdd m₂ a)) (e (Fin.natAdd d b')) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun q _ => by simp [X_pad]
        rw [h1, h2, h3, add_zero]
        have hC2_eq : -(E * (diagonal μ * Y)) a b' + (E * (Y * C₃)) a b' = C₂ a b' := by
          have hmat : -(E * (diagonal μ * Y)) + E * (Y * C₃) = C₂ := by
            calc -(E * (diagonal μ * Y)) + E * (Y * C₃)
                = -(E * (diagonal μ * Y - Y * C₃)) := by rw [Matrix.mul_sub]; abel
              _ = -(E * (-C₂')) := by rw [hSylv]
              _ = E * C₂' := by rw [Matrix.mul_neg, neg_neg]
              _ = C₂ := by dsimp only [C₂']; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mul]
          have hentry := congrFun (congrFun hmat a) b'
          simpa [Matrix.add_apply, Matrix.neg_apply] using hentry
        exact hC2_eq
      · simp_rw [hRBL_entry]
        simp only [R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        have h3 : (B₁₂' * X_pad) (e (Fin.natAdd d b)) (e (Fin.castAdd m₂ a')) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun q _ => by rw [hB12'_bot b q, zero_mul]
        rw [h3, add_zero, hB11'_bot b a']
      · simp_rw [hRBL_entry]
        simp only [R₁_inv, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h3 : (B₁₂' * X_pad) (e (Fin.natAdd d b)) (e (Fin.natAdd d b')) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun q _ => by simp [X_pad]
        rw [h3, add_zero, Finset.sum_eq_single b']
        · simp [C₃]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Combine `hRB_R` and `hRB_L` to verify `S_L * B_fin * Q_R`
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hSL_B_L : ∀ t : Fin m, (S_L * B_fin) i (Fin.castAdd k t) = (P * (R₁ * B_fin_L)) i t := by
      intro t
      have h1 : (S_L * B_fin) i (Fin.castAdd k t) = (P * R₁ * B_fin_L) i t := rfl
      rw [h1, Matrix.mul_assoc]
    have hSL_B_R : ∀ q : Fin k, (S_L * B_fin) i (Fin.natAdd m q) = B₁₂ i q := by
      intro q
      have h1 : (S_L * B_fin) i (Fin.natAdd m q) = (P * (R₁ * B_fin_R)) i q := by
        dsimp only [S_L]; rw [Matrix.mul_assoc]; rfl
      rw [h1, hRB_R]
      dsimp only [B₁₂']
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
    simp_rw [hSL_B_L, hSL_B_R]
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte, Q_R, Fin.val_castAdd, Fin.isLt,
        show ∀ q : Fin k, ¬ (Fin.natAdd m q).val < m by intro q; simp]
      have hsub : ∀ q : Fin k, (⟨(Fin.natAdd m q).val - m, by omega⟩ : Fin k) = q :=
        fun q => Fin.ext (by simp)
      simp_rw [hsub]
      have h1 : ∑ t : Fin m, (P * (R₁ * B_fin_L)) i t * (R₁_inv * P⁻¹) t ⟨j.val, hj⟩ =
          (P * (R₁ * B_fin_L * R₁_inv) * P⁻¹) i ⟨j.val, hj⟩ := by
        rw [← Matrix.mul_apply]
        have hassoc : P * (R₁ * B_fin_L) * (R₁_inv * P⁻¹) = P * (R₁ * B_fin_L * R₁_inv) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [hassoc]
      have h2 : ∑ q : Fin k, B₁₂ i q * (-(X_pad * P⁻¹)) q ⟨j.val, hj⟩ =
          (-(P * (B₁₂' * X_pad) * P⁻¹)) i ⟨j.val, hj⟩ := by
        have hB12_eq : B₁₂ = P * B₁₂' := by
          dsimp only [B₁₂']
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
        rw [← Matrix.mul_apply, Matrix.mul_neg, hB12_eq]
        simp only [Matrix.mul_assoc, Matrix.neg_apply]
      rw [h1, h2, ← Matrix.add_apply, ← sub_eq_add_neg]
      have hcomb : P * (R₁ * B_fin_L * R₁_inv) * P⁻¹ - P * (B₁₂' * X_pad) * P⁻¹ = B₁₁ := by
        calc P * (R₁ * B_fin_L * R₁_inv) * P⁻¹ - P * (B₁₂' * X_pad) * P⁻¹
            = P * (R₁ * B_fin_L * R₁_inv - B₁₂' * X_pad) * P⁻¹ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = P * B₁₁' * P⁻¹ := by rw [hRB_L]
          _ = B₁₁ := by
              dsimp only [B₁₁']
              calc P * (P⁻¹ * B₁₁ * P) * P⁻¹
                  = (P * P⁻¹) * B₁₁ * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
                _ = B₁₁ := by rw [Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul, Matrix.mul_one]
      rw [hcomb]
    · simp only [hj, ↓reduceDIte, Q_R, Fin.val_castAdd, Fin.isLt, mul_zero, Finset.sum_const_zero,
        zero_add, show ∀ q : Fin k, ¬ (Fin.natAdd m q).val < m by intro q; simp]
      rw [Finset.sum_eq_single (⟨j.val - m, by omega⟩ : Fin k)]
      · have heq : m + (j.val - m) = j.val := by omega
        simp [heq]
      · intro q _ hq
        have hne : m + q.val ≠ j.val := fun h => hq (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hA_back, hB_back] at hfinal
  exact pairRankLe_mono hfinal (by omega)

/-- General `(m, n)` upper bound: for all `m n : ℕ` and `A B : Matrix (Fin m) (Fin n) ℂ`,
`PairRankLe A B (m + n / 2)`. -/
private lemma pairRankLe_upper_general :
    ∀ s m n : ℕ, m + n = s → ∀ (A B : Matrix (Fin m) (Fin n) ℂ),
      PairRankLe A B (m + n / 2) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hmn A B
    by_cases hm0 : m = 0
    · subst hm0
      have hA : A = 0 := by ext i; exact Fin.elim0 i
      have hB : B = 0 := by ext i; exact Fin.elim0 i
      rw [hA, hB]
      exact pairRankLe_mono pairRankLe_zero (by omega)
    -- Case 1: `A` does not have full row rank (`ker (toLin' Aᵀ) ≠ ⊥`)
    by_cases hkerA : LinearMap.ker (toLin' Aᵀ) ≠ ⊥
    · have hex_w : ∃ w : Fin m → ℂ, w ≠ 0 ∧ Aᵀ.mulVec w = 0 := by
        by_contra hall
        push Not at hall
        apply hkerA
        rw [Submodule.eq_bot_iff]
        intro w hw
        by_contra hne
        exact hall w hne hw
      obtain ⟨w, hw0, hAw⟩ := hex_w
      obtain ⟨P_col, hPcol_unit, hPcol_last⟩ := exists_inv_matrix_last_col (by omega : 1 ≤ m) w hw0
      let P : Matrix (Fin m) (Fin m) ℂ := P_colᵀ
      have hP_unit : IsUnit P.det := by rwa [Matrix.det_transpose]
      let A' : Matrix (Fin m) (Fin n) ℂ := P * A
      let B' : Matrix (Fin m) (Fin n) ℂ := P * B
      have hA'_last : A' ⟨m - 1, by omega⟩ = 0 := by
        ext j
        have h1 : (Aᵀ.mulVec w) j = 0 := congrFun hAw j
        simp only [A', Matrix.mul_apply, P, transpose_apply, Pi.zero_apply]
        simp only [mulVec, dotProduct, transpose_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcol := congrFun hPcol_last i
        rw [hcol, mul_comm]
      -- Apply IH to the top `m - 1` rows of `(A', B')`
      let A_top : Matrix (Fin (m - 1)) (Fin n) ℂ := fun i j => A' ⟨i.val, by omega⟩ j
      let B_top : Matrix (Fin (m - 1)) (Fin n) ℂ := fun i j => B' ⟨i.val, by omega⟩ j
      have htop_rank : PairRankLe A_top B_top ((m - 1) + n / 2) :=
        ih (m - 1 + n) (by omega) (m - 1) n rfl A_top B_top
      -- Pad back to `m × n` and add the 1 rank-1 last row of `B'`
      let inc : Matrix (Fin m) (Fin (m - 1)) ℂ := fun i j => if i.val = j.val then 1 else 0
      have hpad := pairRankLe_mul inc (1 : Matrix (Fin n) (Fin n) ℂ) htop_rank
      have hlast := pairRankLe_rank1 (0 : ℂ) (1 : ℂ) (Pi.single (⟨m - 1, by omega⟩ : Fin m) 1)
        (B' ⟨m - 1, by omega⟩)
      have hsum := pairRankLe_add hpad hlast
      have hA'_eq : inc * A_top * (1 : Matrix (Fin n) (Fin n) ℂ) +
          (0 : ℂ) • vecMulVec (Pi.single (⟨m - 1, by omega⟩ : Fin m) 1) (B' ⟨m - 1, by omega⟩) = A' := by
        ext i j
        rw [Matrix.mul_one, zero_smul, add_zero, Matrix.mul_apply]
        by_cases hi : i.val < m - 1
        · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (m - 1))]
          · simp [inc, A_top]
          · intro x _ hx; simp [inc, show i.val ≠ x.val from fun h => hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hA'_last]
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [inc, show m - 1 ≠ x.val by omega]
      have hB'_eq : inc * B_top * (1 : Matrix (Fin n) (Fin n) ℂ) +
          (1 : ℂ) • vecMulVec (Pi.single (⟨m - 1, by omega⟩ : Fin m) 1) (B' ⟨m - 1, by omega⟩) = B' := by
        ext i j
        rw [Matrix.mul_one, one_smul, Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply,
          Pi.single_apply]
        by_cases hi : i.val < m - 1
        · have hne : i ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte, zero_mul, add_zero]
          rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (m - 1))]
          · simp [inc, B_top]
          · intro x _ hx; simp [inc, show i.val ≠ x.val from fun h => hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          simp only [↓reduceIte, one_mul]
          have h0 : ∑ x : Fin (m - 1), inc ⟨m - 1, by omega⟩ x * B_top x j = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [inc, show m - 1 ≠ x.val by omega]
          rw [h0, zero_add]
      rw [hA'_eq, hB'_eq] at hsum
      have hback := pairRankLe_mul P⁻¹ (1 : Matrix (Fin n) (Fin n) ℂ) hsum
      have hPA : P⁻¹ * A' * (1 : Matrix (Fin n) (Fin n) ℂ) = A := by
        dsimp only [A']; rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
      have hPB : P⁻¹ * B' * (1 : Matrix (Fin n) (Fin n) ℂ) = B := by
        dsimp only [B']; rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
      rw [hPA, hPB] at hback
      exact pairRankLe_mono hback (by omega)
    -- Case 2: `ker (toLin' Aᵀ) = ⊥`, so `toLin' A` is surjective and `m ≤ n`
    · push Not at hkerA
      have hA_surj : Function.Surjective (toLin' A) := by
        -- `rank A = rank Aᵀ = m`
        have hrk_T : Module.finrank ℂ (LinearMap.range (toLin' Aᵀ)) = m := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' Aᵀ)
          rw [hkerA, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
          exact h1
        have hrk : Module.finrank ℂ (LinearMap.range (toLin' A)) = m := by
          change A.rank = m
          rw [← Matrix.rank_transpose]
          exact hrk_T
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq (by rw [hrk, Module.finrank_fin_fun])
      have hm_le_n : m ≤ n := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' A)
        rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top, Module.finrank_fin_fun,
          Module.finrank_fin_fun] at h1
        omega
      let k := n - m
      have hmk : m + k = n := by omega
      -- Right-inverse section `sec : Fin m → (Fin n → ℂ)` and kernel basis `bK` of `ker (toLin' A)`
      have hsec_ex : ∀ i : Fin m, ∃ v : Fin n → ℂ, A.mulVec v = Pi.single i 1 := fun i =>
        hA_surj (Pi.single i 1)
      choose sec hsec using hsec_ex
      let K_A : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (toLin' A)
      have hK_dim : Module.finrank ℂ K_A = k := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' A)
        rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top, Module.finrank_fin_fun,
          Module.finrank_fin_fun] at h1
        change Module.finrank ℂ (LinearMap.ker (toLin' A)) = k
        omega
      let bK : Module.Basis (Fin (Module.finrank ℂ K_A)) ℂ K_A := Module.finBasis ℂ K_A
      let Q : Matrix (Fin n) (Fin (m + k)) ℂ := fun i j =>
        if hj : j.val < m then sec ⟨j.val, hj⟩ i
        else (bK ⟨j.val - m, by omega⟩ : Fin n → ℂ) i
      let eN : Fin (m + k) ≃ Fin n := finCongr hmk
      let Q_sq : Matrix (Fin n) (Fin n) ℂ := fun i j => Q i (eN.symm j)
      have hQ_unit : IsUnit Q_sq.det := by
        refine isUnit_det_of_linearIndependent_cols Q_sq ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let c₁ : Fin m → ℂ := fun a => c (eN (Fin.castAdd k a))
        let c₂ : Fin (Module.finrank ℂ K_A) → ℂ := fun b => c (eN (Fin.natAdd m ⟨b.val, by omega⟩))
        have hsum : (∑ a : Fin m, c₁ a • sec a) +
            ((∑ b : Fin (Module.finrank ℂ K_A), c₂ b • bK b : K_A) : Fin n → ℂ) = 0 := by
          ext i
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          have hreidx : ∑ j : Fin n, c j * Q_sq i j =
              ∑ j : Fin (m + k), c (eN j) * Q i j :=
            (Fintype.sum_equiv eN (fun j => c (eN j) * Q i j) (fun j => c j * Q_sq i j)
              (fun j => by simp [Q_sq])).symm
          rw [hreidx, Fin.sum_univ_add] at hi
          simp only [Pi.add_apply, Pi.zero_apply, Submodule.coe_sum, SetLike.val_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hi]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp [Q, a.isLt, c₁]
          · let ek : Fin (Module.finrank ℂ K_A) ≃ Fin k := finCongr hK_dim
            rw [← Fintype.sum_equiv ek (fun b => c₂ b * (bK b : Fin n → ℂ) i)
              (fun b => c (eN (Fin.natAdd m b)) * Q i (Fin.natAdd m b))]
            intro b
            have hnot : ¬ (Fin.natAdd m (ek b)).val < m := by simp
            have hsub : (⟨(Fin.natAdd m (ek b)).val - m, by omega⟩ : Fin (Module.finrank ℂ K_A)) = b :=
              Fin.ext (by simp [ek])
            dsimp only [Q, c₂]
            simp only [hnot, ↓reduceDIte, hsub]
            have hidx : (⟨b.val, by omega⟩ : Fin k) = ek b := Fin.ext (by simp [ek])
            rw [hidx]
        -- Apply `toLin' A` to `hsum`: kernel part vanishes, leaving `c₁ = 0`
        have hA_apply : toLin' A (∑ a : Fin m, c₁ a • sec a) = 0 := by
          have h1 := congrArg (toLin' A) hsum
          rw [map_add, map_zero] at h1
          have hK0 : toLin' A ((∑ b : Fin (Module.finrank ℂ K_A), c₂ b • bK b : K_A) : Fin n → ℂ) = 0 :=
            (∑ b : Fin (Module.finrank ℂ K_A), c₂ b • bK b : K_A).2
          simpa [hK0] using h1
        have hc₁0 : ∀ a : Fin m, c₁ a = 0 := by
          intro a
          have h1 : (toLin' A (∑ a' : Fin m, c₁ a' • sec a')) a = 0 := congrFun hA_apply a
          rw [map_sum] at h1
          simp only [map_smul, toLin'_apply, hsec, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul] at h1
          simpa using h1
        have hK_sum0 : (∑ b : Fin (Module.finrank ℂ K_A), c₂ b • bK b : K_A) = 0 := by
          apply Subtype.ext
          simpa [hc₁0] using hsum
        have hc₂0 := Fintype.linearIndependent_iff.mp bK.linearIndependent c₂ hK_sum0
        intro j
        have hj : j = eN (eN.symm j) := (eN.apply_symm_apply j).symm
        rw [hj]
        refine Fin.addCases (fun a => hc₁0 a) (fun b => ?_) (eN.symm j)
        exact hc₂0 ⟨b.val, by omega⟩
      -- Compute `A * Q = (I_m | 0)` and split `B * Q = (B₁₁ | B₁₂)`
      have hAQ : A * Q = fun (i : Fin m) (j : Fin (m + k)) => if i.val = j.val then 1 else 0 := by
        ext i j
        have hcol : (A * Q) i j = (A.mulVec (fun r => Q r j)) i := by
          simp [Matrix.mul_apply, mulVec, dotProduct]
        rw [hcol]
        by_cases hj : j.val < m
        · have hqj : (fun r => Q r j) = sec ⟨j.val, hj⟩ := by ext r; simp [Q, hj]
          rw [hqj, hsec, Pi.single_apply]
          by_cases heq : i.val = j.val
          · have hfin : i = ⟨j.val, hj⟩ := Fin.ext heq
            simp [hfin]
          · have hfin : i ≠ ⟨j.val, hj⟩ := fun h => heq (congrArg Fin.val h)
            simp [hfin, heq]
        · have hqj : (fun r => Q r j) = (bK ⟨j.val - m, by omega⟩ : Fin n → ℂ) := by
            ext r; simp [Q, hj]
          rw [hqj]
          have h0 : A.mulVec (bK ⟨j.val - m, by omega⟩ : Fin n → ℂ) = 0 :=
            (bK ⟨j.val - m, by omega⟩).2
          rw [h0, Pi.zero_apply]
          have hne : i.val ≠ j.val := by omega
          simp [hne]
      let B₁₁ : Matrix (Fin m) (Fin m) ℂ := fun i j => (B * Q) i ⟨j.val, by omega⟩
      let B₁₂ : Matrix (Fin m) (Fin k) ℂ := fun i q => (B * Q) i ⟨m + q.val, by omega⟩
      have hBQ_eq : B * Q = fun (i : Fin m) (j : Fin (m + k)) =>
          if hj : j.val < m then B₁₁ i ⟨j.val, hj⟩ else B₁₂ i ⟨j.val - m, by omega⟩ := by
        ext i j
        by_cases hj : j.val < m
        · simp [B₁₁, hj]
        · simp only [hj, ↓reduceDIte, B₁₂]
          exact congrArg ((B * Q) i) (Fin.ext (by dsimp; omega))
      -- Reduce `(A, B)` to `(A * Q, B * Q)` via right-mul by `Q_sq⁻¹` (reindexed by `eN`)
      suffices hred : PairRankLe (A * Q) (B * Q) (m + n / 2) by
        let Q_back : Matrix (Fin (m + k)) (Fin n) ℂ := fun i j => Q_sq⁻¹ (eN i) j
        have h1 := pairRankLe_mul (1 : Matrix (Fin m) (Fin m) ℂ) Q_back hred
        have hQQ : Q * Q_back = 1 := by
          ext i j
          rw [Matrix.mul_apply]
          have hsum : ∑ t : Fin (m + k), Q i t * Q_back t j = ∑ t : Fin n, Q_sq i t * Q_sq⁻¹ t j :=
            Fintype.sum_equiv eN _ _ (fun t => by simp [Q_sq, Q_back])
          rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv Q_sq hQ_unit]
        rwa [Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hQQ,
          Matrix.mul_one, Matrix.mul_one] at h1
      -- Now dispatch on `k = 0`, `ker (toLin' B₁₂) ≠ ⊥`, or controllable (`ker (toLin' B₁₂) = ⊥`)
      by_cases hk0 : k = 0
      · have hmn_eq : m = n := by omega
        let E : Matrix (Fin m) (Fin (m + k)) ℂ := fun i j => if i.val = j.val then 1 else 0
        let E_inv : Matrix (Fin (m + k)) (Fin m) ℂ := fun i j => if i.val = j.val then 1 else 0
        have hEE : E_inv * E = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin m)]
          · simp [E, E_inv, Fin.ext_iff]
          · intro t _ ht; simp [E_inv, show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsq := pairRankLe_id_square m ((B * Q) * E_inv)
        have hmul := pairRankLe_mul (1 : Matrix (Fin m) (Fin m) ℂ) E hsq
        have hA_eq : (1 : Matrix (Fin m) (Fin m) ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) * E = A * Q := by
          rw [Matrix.one_mul, Matrix.one_mul, hAQ]
        have hB_eq : (1 : Matrix (Fin m) (Fin m) ℂ) * ((B * Q) * E_inv) * E = B * Q := by
          rw [Matrix.one_mul, Matrix.mul_assoc, hEE, Matrix.mul_one]
        rw [hA_eq, hB_eq] at hmul
        exact pairRankLe_mono hmul (by omega)
      · by_cases hkerB12 : LinearMap.ker (toLin' B₁₂) ≠ ⊥
        · -- Drop one zero column and apply IH on `(m, n - 1)`
          have hex_v : ∃ v : Fin k → ℂ, v ≠ 0 ∧ B₁₂.mulVec v = 0 := by
            by_contra hall; push Not at hall
            apply hkerB12
            rw [Submodule.eq_bot_iff]
            intro v hv; by_contra hne; exact hall v hne hv
          obtain ⟨v, hv0, hBv⟩ := hex_v
          obtain ⟨Q₂, hQ2_unit, hQ2_last⟩ := exists_inv_matrix_last_col (by omega : 1 ≤ k) v hv0
          let Q_blk : Matrix (Fin (m + k)) (Fin (m + k)) ℂ := fun i j =>
            if hi : i.val < m then (if i.val = j.val then 1 else 0)
            else if hj : j.val < m then 0
            else Q₂ ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩
          let Q_blk_inv : Matrix (Fin (m + k)) (Fin (m + k)) ℂ := fun i j =>
            if hi : i.val < m then (if i.val = j.val then 1 else 0)
            else if hj : j.val < m then 0
            else Q₂⁻¹ ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩
          have hQblk_mul : Q_blk * Q_blk_inv = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_add]
            by_cases hi : i.val < m
            · by_cases hj : j.val < m
              · have hright : ∑ t : Fin k, Q_blk i (Fin.natAdd m t) * Q_blk_inv (Fin.natAdd m t) j = 0 := by
                  refine Finset.sum_eq_zero fun t _ => by simp [Q_blk, hi, show i.val ≠ m + t.val by omega]
                rw [hright, add_zero, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
                · simp [Q_blk, Q_blk_inv, hi, Fin.ext_iff]
                · intro t _ ht; simp [Q_blk, hi, show i.val ≠ t.val from fun h => ht (Fin.ext h.symm)]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have h1 : ∑ t : Fin m, Q_blk i (Fin.castAdd k t) * Q_blk_inv (Fin.castAdd k t) j = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [Q_blk_inv, t.isLt, show t.val ≠ j.val by omega]
                have h2 : ∑ t : Fin k, Q_blk i (Fin.natAdd m t) * Q_blk_inv (Fin.natAdd m t) j = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [Q_blk, hi, show i.val ≠ m + t.val by omega]
                have hij_ne : i ≠ j := fun h => by subst h; exact hj hi
                rw [h1, h2, add_zero]; simp [hij_ne]
            · by_cases hj : j.val < m
              · have h1 : ∑ t : Fin m, Q_blk i (Fin.castAdd k t) * Q_blk_inv (Fin.castAdd k t) j = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [Q_blk, hi, t.isLt]
                have h2 : ∑ t : Fin k, Q_blk i (Fin.natAdd m t) * Q_blk_inv (Fin.natAdd m t) j = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [Q_blk_inv, hj]
                have hij_ne : i ≠ j := fun h => by subst h; exact hi hj
                rw [h1, h2, add_zero]; simp [hij_ne]
              · have h1 : ∑ t : Fin m, Q_blk i (Fin.castAdd k t) * Q_blk_inv (Fin.castAdd k t) j = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [Q_blk, hi, t.isLt]
                rw [h1, zero_add]
                have h2 : ∑ t : Fin k, Q_blk i (Fin.natAdd m t) * Q_blk_inv (Fin.natAdd m t) j =
                    (Q₂ * Q₂⁻¹) ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
                  rw [Matrix.mul_apply]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  have hnot : ¬ (Fin.natAdd m t).val < m := by simp
                  have hsub : (⟨(Fin.natAdd m t).val - m, by omega⟩ : Fin k) = t := Fin.ext (by simp)
                  simp only [Q_blk, Q_blk_inv, hi, hj, hnot, ↓reduceDIte, hsub]
                rw [h2, Matrix.mul_nonsing_inv Q₂ hQ2_unit, Matrix.one_apply]
                simp only [Fin.ext_iff]
                by_cases hij : i.val = j.val
                · simp [hij]
                · have hne : i.val - m ≠ j.val - m := by omega
                  simp [hij, hne]
          let A2 : Matrix (Fin m) (Fin (m + k)) ℂ := A * Q * Q_blk
          let B2 : Matrix (Fin m) (Fin (m + k)) ℂ := B * Q * Q_blk
          have hA2_last : ∀ i : Fin m, A2 i ⟨m + k - 1, by omega⟩ = 0 := by
            intro i
            dsimp only [A2]
            rw [Matrix.mul_apply, hAQ]
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases htm : t.val < m
            · have hne : t.val ≠ m + k - 1 := by omega
              simp [Q_blk, htm, hne]
            · have hne : i.val ≠ t.val := by omega
              simp [hne]
          have hB2_last : ∀ i : Fin m, B2 i ⟨m + k - 1, by omega⟩ = 0 := by
            intro i
            dsimp only [B2]
            rw [Matrix.mul_apply, Fin.sum_univ_add]
            have h1 : ∑ t : Fin m, (B * Q) i (Fin.castAdd k t) * Q_blk (Fin.castAdd k t) ⟨m + k - 1, by omega⟩ = 0 := by
              refine Finset.sum_eq_zero fun t _ => ?_
              simp [Q_blk, t.isLt, show t.val ≠ m + k - 1 by omega]
            rw [h1, zero_add]
            have h2 : ∑ t : Fin k, (B * Q) i (Fin.natAdd m t) * Q_blk (Fin.natAdd m t) ⟨m + k - 1, by omega⟩ =
                (B₁₂.mulVec v) i := by
              simp only [mulVec, dotProduct]
              refine Finset.sum_congr rfl fun t _ => ?_
              have hnot1 : ¬ (Fin.natAdd m t).val < m := by simp
              have hnot2 : ¬ (m + k - 1 < m) := by omega
              have hsub1 : (⟨(Fin.natAdd m t).val - m, by omega⟩ : Fin k) = t := Fin.ext (by simp)
              have hsub2 : (⟨m + k - 1 - m, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [Q_blk, hnot1, hnot2, ↓reduceDIte, hsub1, hsub2]
              rw [congrFun hQ2_last t]
              rfl
            rw [h2, hBv, Pi.zero_apply]
          -- Drop last column of `(A2, B2)` and apply IH on `(m, n - 1)`
          let A_sub : Matrix (Fin m) (Fin (n - 1)) ℂ := fun i j => A2 i ⟨j.val, by omega⟩
          let B_sub : Matrix (Fin m) (Fin (n - 1)) ℂ := fun i j => B2 i ⟨j.val, by omega⟩
          have hsub_rank : PairRankLe A_sub B_sub (m + (n - 1) / 2) :=
            ih (m + (n - 1)) (by omega) m (n - 1) rfl A_sub B_sub
          let pad : Matrix (Fin (n - 1)) (Fin (m + k)) ℂ := fun i j => if i.val = j.val then 1 else 0
          have hpad := pairRankLe_mul (1 : Matrix (Fin m) (Fin m) ℂ) pad hsub_rank
          have hA_pad : (1 : Matrix (Fin m) (Fin m) ℂ) * A_sub * pad = A2 := by
            ext i j
            rw [Matrix.one_mul, Matrix.mul_apply]
            by_cases hj : j.val < n - 1
            · rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin (n - 1))]
              · simp [A_sub, pad]
              · intro t _ ht; simp [pad, show t.val ≠ j.val from fun h => ht (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have heq : j = ⟨m + k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq, hA2_last i]
              refine Finset.sum_eq_zero fun t _ => by simp [pad, show t.val ≠ m + k - 1 by omega]
          have hB_pad : (1 : Matrix (Fin m) (Fin m) ℂ) * B_sub * pad = B2 := by
            ext i j
            rw [Matrix.one_mul, Matrix.mul_apply]
            by_cases hj : j.val < n - 1
            · rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin (n - 1))]
              · simp [B_sub, pad]
              · intro t _ ht; simp [pad, show t.val ≠ j.val from fun h => ht (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have heq : j = ⟨m + k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq, hB2_last i]
              refine Finset.sum_eq_zero fun t _ => by simp [pad, show t.val ≠ m + k - 1 by omega]
          rw [hA_pad, hB_pad] at hpad
          have hback := pairRankLe_mul (1 : Matrix (Fin m) (Fin m) ℂ) Q_blk_inv hpad
          have hA2_back : (1 : Matrix (Fin m) (Fin m) ℂ) * A2 * Q_blk_inv = A * Q := by
            dsimp only [A2]; rw [Matrix.one_mul, Matrix.mul_assoc, hQblk_mul, Matrix.mul_one]
          have hB2_back : (1 : Matrix (Fin m) (Fin m) ℂ) * B2 * Q_blk_inv = B * Q := by
            dsimp only [B2]; rw [Matrix.one_mul, Matrix.mul_assoc, hQblk_mul, Matrix.mul_one]
          rw [hA2_back, hB2_back] at hback
          exact pairRankLe_mono hback (by omega)
        · push Not at hkerB12
          have hgoal := pairRankLe_full_row_rank_ctrl (by omega : 1 ≤ k) B₁₁ B₁₂ hkerB12
          rw [hAQ, hBQ_eq]
          exact pairRankLe_mono hgoal (by omega)

end TensorRankTwo

/-- The maximal rank of a $2 \times m \times n$ tensor is $m + \min(m, \lfloor n/2 \rfloor)$
[Fri12, (5.13)]; equivalently [BFZ24, (4.9)]. -/
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  have _ := hm
  have hupper : ∀ T : Holor ℂ [2, m, n], T.cprank ≤ m + min m (n / 2) := by
    intro T
    have h1 : T.cprank ≤ 2 * m :=
      (pairRankLe_iff_cprank_le T).mp (pairRankLe_two_mul (slice0 T) (slice1 T))
    have h2 : T.cprank ≤ m + n / 2 :=
      (pairRankLe_iff_cprank_le T).mp (pairRankLe_upper_general (m + n) m n rfl (slice0 T) (slice1 T))
    omega
  obtain ⟨T₀, hT₀⟩ := lower_bound_exists hmn
  refine ⟨⟨T₀, le_antisymm (hupper T₀) hT₀⟩, ?_⟩
  rintro _ ⟨T, rfl⟩
  exact hupper T

end Arxiv.«0805.3777»
