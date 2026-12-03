module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

@[expose] public section

/-!
# Lexicographically maximal vanishing sums of `n`-th roots of unity

We resolve MathOverflow question 504554 (asked by `John_zyj` on December 2, 2025) in the negative,
and establish matching positive optimality and cyclotomic span dichotomy theorems explaining both
why the conjecture fails at `n = 210` and why it succeeds for all small multiples of `6`, all even
cardinalities, and all `3`-smooth orders `n = 2^a * 3^b`:

1. **Counterexample at `n = 210` and infinite family for all `210 ∣ n`**: An explicit `23`-element
   subset `E23 ⊆ {0, ..., 133}` certified by an exact four-term polynomial identity in `ℤ[X]`
   yields, for `n = 210` and `m = 187`, a feasible vanishing set with `76` consecutive leading ones
   (versus at most `69` for every candidate `A_k(210, 187)`). More generally, for every `d ≥ 1`
   and `n = 210 * d`, the conjecture fails at all `35 * d - 16` consecutive odd cardinalities
   `m ∈ {140 * d + 11, ..., 210 * d - 23}` (`19` odd cardinalities `{151, ..., 187}` at `n = 210`),
   and achieves `76 * d = (38 / 105) * n` leading ones at `m = 210 * d - 23`.
2. **Universal even-`m` unique optimality**: For every even `n ≥ 4` and every even
   `m ∈ {2, ..., n - 2}`, `evenCandidate n m` is the unique lexicographically maximal solution not
   only over `{0, 1}^n` but over the full continuous feasible polytope in `[0, 1]^n`.
3. **Three-regime structure of `A*(n, m)`, odd prefix ceiling, boundary optimality, and half-circle
   barrier**: For every `n = 6 * q` (`q ≥ 1`) and `m = 2 * t + 3 ∈ {3, ..., n - 3}`, we determine
   the unique optimal triangle index `optTriangleIndex q t` and exact leading-ones length
   `min (t + 1) (2 * q - 1)`, prove that no continuous `[0, 1]^n` solution has `t + 2` leading ones
   (so `A*(n, m)` achieves the exact optimal prefix length for all odd `m ≤ 2 * n / 3 + 1`), prove
   unique lexicographic optimality of `A*(n, 3)` and `A*(n, n - 3)` for all `6 ∣ n`, and prove the
   universal odd half-circle span barrier `max B - min B > n / 2` for all `n ≥ 3`.
4. **Complete `3`-smooth positive theorem**: For every `n = 2^a * 3^b` (`a, b ≥ 1`) and every
   `m ∈ {2, ..., n - 2}` (both even and odd), `A*(n, m)` is the unique lexicographically maximal
   feasible subset.
5. **Complete `ω(n) ≤ 4` odd-span dichotomy and sharp `(19 / 30) * n` threshold**: Via radical
   decimation and a self-contained proof of the Lam-Leung signed fiber decomposition for two and
   three odd primes, among all positive multiples `n` of `6` with at most four distinct prime
   factors, a nonempty odd-cardinality vanishing subset `B ⊆ {0, ..., n - 1}` of span
   `max B - min B < 2 * n / 3` exists if and only if `n.primeFactors = {2, 3, 5, 7}`; when
   `n.primeFactors = {2, 3, 5, 7}`, the exact minimum odd vanishing span is `(19 / 30) * n`,
   attained by the `d`-dilation of `E23`. In particular, no multiple `n < 210` of `6` admits an odd
   feasible set with `n / 3` consecutive leading ones.
-/

namespace Mathoverflow504554

/-! ## Section 1: Problem setup, roots of unity, and the `210 ∣ n` disproof -/

/-- The `k`-th power `exp(2πi k / n)` of the standard primitive `n`-th root of unity. -/
noncomputable def zeta (n k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))

/-- A subset `A ⊆ {0, ..., n - 1}` is feasible for `(n, m)` if `|A| = m` and
`∑ k ∈ A, zeta n k = 0`. -/
def IsFeasible (n m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range n ∧ A.card = m ∧ ∑ k ∈ A, zeta n k = 0

/-- Left-to-right lexicographic order (with `1 > 0`) on indicator vectors in `{0, 1}^n`. -/
def IndLexLe (n : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ i < n, (i ∈ A ↔ i ∈ B)) ∨
    ∃ j < n, (∀ i < j, (i ∈ A ↔ i ∈ B)) ∧ j ∉ A ∧ j ∈ B

/-- Strict left-to-right lexicographic order (with `1 > 0`) on indicator vectors in `{0, 1}^n`. -/
def IndLexLt (n : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ j < n, (∀ i < j, (i ∈ A ↔ i ∈ B)) ∧ j ∉ A ∧ j ∈ B

/-- A subset `A` is lexicographically maximal among all feasible subsets for `(n, m)`. -/
def IsLexMax (n m : ℕ) (A : Finset ℕ) : Prop :=
  IsFeasible n m A ∧ ∀ B : Finset ℕ, IsFeasible n m B → IndLexLe n B A

/-- The conjectured optimal set `A^even(n, m) = {0, ..., m/2 - 1} ∪ {n/2, ..., n/2 + m/2 - 1}`
for even `m`. -/
def evenCandidate (n m : ℕ) : Finset ℕ :=
  Finset.range (m / 2) ∪ Finset.Ico (n / 2) (n / 2 + m / 2)

/-- Single greedy step scanning index `i` and inserting the antipodal pair `{i, i + n / 2}` when
more pairs are needed and neither endpoint lies in the current set. -/
def greedyPairStep (n : ℕ) (st : Finset ℕ × ℕ) (i : ℕ) : Finset ℕ × ℕ :=
  if st.2 = 0 then st
  else if i ∉ st.1 ∧ i + n / 2 ∉ st.1 then
    (insert i (insert (i + n / 2) st.1), st.2 - 1)
  else st

/-- The greedy odd-`m` candidate `A_k(n, m)` starting from the equilateral triangle
`T_k = {k, k + n/3, k + 2*(n/3)}` and inserting the first `(m - 3) / 2` disjoint antipodal pairs
`{i, i + n/2}` as `i` scans `0, 1, ..., n/2 - 1`. -/
def oddCandidate (n m k : ℕ) : Finset ℕ :=
  ((List.range (n / 2)).foldl (greedyPairStep n)
    ({k, k + n / 3, k + 2 * (n / 3)}, (m - 3) / 2)).1

@[simp]
private lemma zeta_zero (n : ℕ) : zeta n 0 = 1 := by
  simp [zeta]

private lemma zeta_eq_pow (n k : ℕ) : zeta n k = zeta n 1 ^ k := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  simp
  ring

private lemma zeta_add (n a b : ℕ) : zeta n (a + b) = zeta n a * zeta n b := by
  rw [zeta_eq_pow n (a + b), zeta_eq_pow n a, zeta_eq_pow n b, pow_add]

private lemma zeta_mul_cancel {n d k : ℕ} (hd : 0 < d) :
    zeta (d * n) (d * k) = zeta n k := by
  unfold zeta
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  congr 1
  push_cast
  field_simp [hdc]

private lemma zeta_mul_cancel_right {n d k : ℕ} (hd : 0 < d) :
    zeta (n * d) (d * k) = zeta n k := by
  rw [mul_comm n d]
  exact zeta_mul_cancel hd

private lemma zeta_self {n : ℕ} (hn : 0 < n) : zeta n n = 1 := by
  unfold zeta
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hnc]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_mod {n : ℕ} (hn : 0 < n) (k : ℕ) : zeta n (k % n) = zeta n k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [zeta_add, zeta_eq_pow n (n * (k / n)), pow_mul, ← zeta_eq_pow, zeta_self hn, one_pow,
    one_mul]

private lemma zeta_ne_one_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) : zeta n k ≠ 1 := by
  unfold zeta
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨z, hz⟩
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (k : ℂ) = (z : ℂ) * (n : ℂ) := by
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      exact (div_eq_iff hnc).mp hz
    have h3 : (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((z : ℂ) * (n : ℂ)) := by
      linear_combination h2
    exact mul_left_cancel₀ hpi h3
  have hzint : (k : ℤ) = z * (n : ℤ) := by
    exact_mod_cast h1
  have hpos : 0 < z := by
    by_contra hle
    have hznonpos : z * (n : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have hge : (n : ℤ) ≤ z * (n : ℤ) := le_mul_of_one_le_left (by omega) hpos
  omega

private lemma isPrimitiveRoot_zeta {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n 1) n := by
  refine IsPrimitiveRoot.iff_def (zeta n 1) n |>.mpr ⟨?_, ?_⟩
  · rw [← zeta_eq_pow]
    exact zeta_self hn
  · intro l hl
    rw [← zeta_eq_pow, ← zeta_mod hn] at hl
    by_contra hndvd
    have hpos : 0 < l % n := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    exact zeta_ne_one_of_lt hpos (Nat.mod_lt l hn) hl

private lemma zeta_half {M : ℕ} (hM : 0 < M) : zeta (2 * M) M = -1 := by
  unfold zeta
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / ((2 * M : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hMc]
  rw [harg]
  exact Complex.exp_pi_mul_I

private lemma zeta_add_half {M : ℕ} (hM : 0 < M) (k : ℕ) :
    zeta (2 * M) (k + M) = -zeta (2 * M) k := by
  rw [zeta_add, zeta_half hM, mul_neg_one]

private lemma sum_range_zeta_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, zeta n k = 0 := by
  have hsub : zeta n 1 - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one_of_lt (by omega) hn)
  have hmul : (∑ k ∈ Finset.range n, zeta n 1 ^ k) * (zeta n 1 - 1) = 0 := by
    rw [geom_sum_mul, ← zeta_eq_pow, zeta_self (by omega), sub_self]
  have hsum : ∑ k ∈ Finset.range n, zeta n 1 ^ k = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hsub
  simpa only [← zeta_eq_pow] using hsum

private lemma sum_sdiff_zeta_eq_zero {n : ℕ} (hn : 2 ≤ n) {B : Finset ℕ}
    (hB : B ⊆ Finset.range n) (hsum : ∑ k ∈ B, zeta n k = 0) :
    ∑ k ∈ Finset.range n \ B, zeta n k = 0 := by
  have htot := sum_range_zeta_eq_zero hn
  rw [← Finset.sum_sdiff hB, hsum, add_zero] at htot
  exact htot

private lemma zeta_triangle_sum {r : ℕ} (hr : 0 < r) (k : ℕ) :
    zeta (3 * r) k + zeta (3 * r) (k + r) + zeta (3 * r) (k + 2 * r) = 0 := by
  have h3 := sum_range_zeta_eq_zero (show 2 ≤ 3 by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
  have hmul :
      zeta (3 * r) k + zeta (3 * r) (k + r) + zeta (3 * r) (k + 2 * r) =
        zeta (3 * r) k * (zeta 3 0 + zeta 3 1 + zeta 3 2) := by
    have h1 : zeta (3 * r) r = zeta 3 1 := by
      have := zeta_mul_cancel_right (n := 3) (k := 1) hr
      simpa using this
    have h2 : zeta (3 * r) (2 * r) = zeta 3 2 := by
      have := zeta_mul_cancel_right (n := 3) (k := 2) hr
      simpa [mul_comm] using this
    rw [zeta_add, zeta_add, h1, h2, zeta_zero]
    ring
  rw [hmul, h3, mul_zero]

private lemma alt_geom_zeta_eq_zero {M p s : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (hs : 0 < s)
    (hM : M = p * s) :
    ∑ j ∈ Finset.range p, (-1 : ℂ) ^ j * zeta (2 * M) (j * s) = 0 := by
  set w : ℂ := -zeta (2 * M) s
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * zeta (2 * M) (j * s) = w ^ j := by
    intro j
    simp only [w]
    rw [neg_eq_neg_one_mul (zeta (2 * M) s), mul_pow,
      zeta_eq_pow (2 * M) (j * s), zeta_eq_pow (2 * M) s, ← pow_mul, mul_comm s j]
  simp_rw [hterm]
  have hwp : w ^ p = 1 := by
    rw [← hterm, hodd.neg_one_pow, ← hM, zeta_half (by nlinarith)]
    ring
  have hw1 : w ≠ 1 := by
    intro h
    have hz : zeta (2 * M) s = -1 := by
      have : -zeta (2 * M) s = 1 := h
      linear_combination -this
    have hz2 : zeta (2 * M) (2 * s) = 1 := by
      have : 2 * s = s + s := by ring
      rw [this, zeta_add, hz]
      ring
    exact zeta_ne_one_of_lt (by omega) (by nlinarith) hz2
  have hmul : (∑ j ∈ Finset.range p, w ^ j) * (w - 1) = 0 := by
    rw [geom_sum_mul, hwp, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw1)

/-- Strict lexicographic inequality `IndLexLt n A B` is irreflexive. -/
theorem indLexLt_irrefl (n : ℕ) (A : Finset ℕ) : ¬ IndLexLt n A A := by
  rintro ⟨j, -, -, hnot, hmem⟩
  exact hnot hmem

/-- Strict lexicographic inequality `IndLexLt n` is transitive. -/
theorem indLexLt_trans {n : ℕ} {A B C : Finset ℕ}
    (hAB : IndLexLt n A B) (hBC : IndLexLt n B C) : IndLexLt n A C := by
  rcases hAB with ⟨j₁, hj₁, heq₁, hnA, hB⟩
  rcases hBC with ⟨j₂, hj₂, heq₂, hnB, hC⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, hj₁, fun i hi => (heq₁ i hi).trans (heq₂ i (lt_trans hi hlt)), hnA, ?_⟩
    exact (heq₂ j₁ hlt).mp hB
  · exact False.elim (hnB hB)
  · refine ⟨j₂, hj₂, fun i hi => (heq₁ i (lt_trans hi hgt)).trans (heq₂ i hi), ?_, hC⟩
    exact fun hA => hnB ((heq₁ j₂ hgt).mp hA)

/-- Negating `IndLexLe n A B` is equivalent to `IndLexLt n B A`. -/
theorem indLexLe_not_iff_indLexLt (n : ℕ) (A B : Finset ℕ) :
    ¬ IndLexLe n A B ↔ IndLexLt n B A := by
  constructor
  · intro hnot
    have hdiff : ∃ j < n, ¬ (j ∈ A ↔ j ∈ B) := by
      by_contra hall
      apply hnot
      left
      intro i hi
      by_contra hni
      exact hall ⟨i, hi, hni⟩
    let j := Nat.find hdiff
    have hj_spec : j < n ∧ ¬ (j ∈ A ↔ j ∈ B) := Nat.find_spec hdiff
    have hj_min : ∀ i < j, (i ∈ A ↔ i ∈ B) := by
      intro i hi
      by_contra hni
      exact Nat.find_min hdiff hi ⟨lt_trans hi hj_spec.1, hni⟩
    by_cases hjA : j ∈ A
    · have hjB : j ∉ B := fun hb => hj_spec.2 ⟨fun _ => hb, fun _ => hjA⟩
      exact ⟨j, hj_spec.1, fun i hi => (hj_min i hi).symm, hjB, hjA⟩
    · have hjB : j ∈ B := by
        by_contra hb
        exact hj_spec.2 ⟨fun ha => False.elim (hjA ha), fun h => False.elim (hb h)⟩
      exact False.elim (hnot (Or.inr ⟨j, hj_spec.1, hj_min, hjA, hjB⟩))
  · rintro ⟨j, hj, heq, hnB, hA⟩ hle
    rcases hle with hall | ⟨j', hj', heq', hnA', hB'⟩
    · exact hnB ((hall j hj).mp hA)
    · rcases lt_trichotomy j j' with hlt | rfl | hgt
      · exact hnB ((heq' j hlt).mp hA)
      · exact hnA' hA
      · exact hnA' ((heq j' hgt).mp hB')

/-- `IndLexLe n` is total on all pairs of finite sets. -/
theorem indLexLe_total (n : ℕ) (A B : Finset ℕ) : IndLexLe n A B ∨ IndLexLe n B A := by
  by_cases h : IndLexLe n A B
  · exact Or.inl h
  · exact Or.inr (Or.inr ((indLexLe_not_iff_indLexLt n A B).mp h))

/-- `IndLexLe n` is antisymmetric on subsets of `Finset.range n`. -/
theorem indLexLe_antisymm {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hB : B ⊆ Finset.range n)
    (hAB : IndLexLe n A B) (hBA : IndLexLe n B A) : A = B := by
  rcases hAB with hall | hlt
  · ext i
    by_cases hi : i < n
    · exact hall i hi
    · constructor
      · intro h
        exact False.elim (hi (Finset.mem_range.mp (hA h)))
      · intro h
        exact False.elim (hi (Finset.mem_range.mp (hB h)))
  · exact False.elim (((indLexLe_not_iff_indLexLt n B A).mpr hlt) hBA)

/-- For every even `n ≥ 4` and even `m ∈ {2, ..., n - 2}`, `evenCandidate n m` is feasible. -/
theorem evenCandidate_isFeasible {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) :
    IsFeasible n m (evenCandidate n m) := by
  rcases hne with ⟨M, rfl⟩
  rcases hme with ⟨t, rfl⟩
  have hM : 2 ≤ M := by omega
  have ht1 : 1 ≤ t := by omega
  have htM : t < M := by omega
  have heq : evenCandidate (M + M) (t + t) = Finset.range t ∪ Finset.Ico M (M + t) := by
    unfold evenCandidate
    have h1 : (t + t) / 2 = t := by omega
    have h2 : (M + M) / 2 = M := by omega
    rw [h1, h2]
  rw [heq]
  have hdisj : Disjoint (Finset.range t) (Finset.Ico M (M + t)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
    omega
  · rw [Finset.sum_union hdisj]
    have hshift : ∑ k ∈ Finset.Ico M (M + t), zeta (M + M) k =
        ∑ k ∈ Finset.range t, -zeta (M + M) k := by
      have himg : Finset.Ico M (M + t) = (Finset.range t).image (fun k => k + M) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          exact ⟨x - M, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2M : M + M = 2 * M := by ring
      rw [h2M, zeta_add_half (by omega)]
    rw [hshift, Finset.sum_neg_distrib, add_neg_cancel]

private lemma foldl_greedyPairStep_invariant {M : ℕ} (hM : 0 < M) :
    ∀ (l : List ℕ) (cur : Finset ℕ) (rem : ℕ),
      (∀ i ∈ l, i < M) →
      l.Nodup →
      cur ⊆ Finset.range (2 * M) →
      ∑ k ∈ cur, zeta (2 * M) k = 0 →
      let res := l.foldl (greedyPairStep (2 * M)) (cur, rem)
      cur ⊆ res.1 ∧
      res.1 ⊆ Finset.range (2 * M) ∧
      res.1.card + 2 * res.2 = cur.card + 2 * rem ∧
      (∑ k ∈ res.1, zeta (2 * M) k = 0) ∧
      ((l.filter (fun i => i ∉ cur ∧ i + M ∉ cur)).length ≥ rem → res.2 = 0) := by
  intro l
  induction l with
  | nil =>
    intro cur rem _ _ hsub hsum
    refine ⟨Finset.Subset.rfl, hsub, rfl, hsum, ?_⟩
    simp
  | cons a tl ih =>
    intro cur rem hlt hnd hsub hsum
    rw [List.nodup_cons] at hnd
    have haM : a < M := hlt a List.mem_cons_self
    have htl : ∀ i ∈ tl, i < M := fun i hi => hlt i (List.mem_cons_of_mem a hi)
    have hhalf : 2 * M / 2 = M := by omega
    simp only [List.foldl_cons]
    by_cases hrem : rem = 0
    · subst hrem
      have hstep : greedyPairStep (2 * M) (cur, 0) a = (cur, 0) := by
        simp [greedyPairStep]
      rw [hstep]
      simpa using ih cur 0 htl hnd.2 hsub hsum
    · by_cases hfree : a ∉ cur ∧ a + M ∉ cur
      · have hstep : greedyPairStep (2 * M) (cur, rem) a =
            (insert a (insert (a + M) cur), rem - 1) := by
          simp [greedyPairStep, hrem, hhalf, hfree]
        rw [hstep]
        set cur' : Finset ℕ := insert a (insert (a + M) cur)
        have hsub' : cur' ⊆ Finset.range (2 * M) := by
          intro x hx
          simp only [cur', Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by omega)
          · exact hsub hx
        have hne : a ≠ a + M := by omega
        have hcard' : cur'.card = cur.card + 2 := by
          have h1 : a ∉ insert (a + M) cur := by
            rw [Finset.mem_insert, not_or]
            exact ⟨hne, hfree.1⟩
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hfree.2]
        have hsum' : ∑ k ∈ cur', zeta (2 * M) k = 0 := by
          have h1 : a ∉ insert (a + M) cur := by
            rw [Finset.mem_insert, not_or]
            exact ⟨hne, hfree.1⟩
          rw [Finset.sum_insert h1, Finset.sum_insert hfree.2, zeta_add_half hM, hsum]
          ring
        have hrec := ih cur' (rem - 1) htl hnd.2 hsub' hsum'
        refine ⟨(Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans hrec.1),
          hrec.2.1, ?_, hrec.2.2.2.1, ?_⟩
        · rw [hrec.2.2.1, hcard']
          omega
        · intro hcnt
          apply hrec.2.2.2.2
          have hsame : tl.filter (fun i => i ∉ cur' ∧ i + M ∉ cur') =
              tl.filter (fun i => i ∉ cur ∧ i + M ∉ cur) := by
            refine List.filter_congr fun i hi => ?_
            have hiM : i < M := htl i hi
            have hia : i ≠ a := fun h => hnd.1 (h ▸ hi)
            have hiaM : i ≠ a + M := by omega
            have hiMa : i + M ≠ a := by omega
            have hiMaM : i + M ≠ a + M := by omega
            simp [cur', Finset.mem_insert, hia, hiaM, hiMa]
          rw [hsame]
          rw [List.filter_cons_of_pos (by simpa using hfree), List.length_cons] at hcnt
          omega
      · have hstep : greedyPairStep (2 * M) (cur, rem) a = (cur, rem) := by
          simp [greedyPairStep, hrem, hhalf, hfree]
        rw [hstep]
        have hrec := ih cur rem htl hnd.2 hsub hsum
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        intro hcnt
        rw [List.filter_cons_of_neg (by simpa using hfree)] at hcnt
        exact hrec.2.2.2.2 hcnt

private lemma foldl_greedyPairStep_notMem {M x : ℕ} (hxM : x < M) :
    ∀ (l : List ℕ) (cur : Finset ℕ) (rem : ℕ),
      (∀ i ∈ l, i < M) →
      x ∉ cur →
      (x + M ∈ cur ∨ x ∉ l) →
      x ∉ (l.foldl (greedyPairStep (2 * M)) (cur, rem)).1 := by
  intro l
  induction l with
  | nil =>
    intro cur _ _ hnot _
    simpa using hnot
  | cons a tl ih =>
    intro cur rem hlt hnot hblk
    have haM : a < M := hlt a List.mem_cons_self
    have htl : ∀ i ∈ tl, i < M := fun i hi => hlt i (List.mem_cons_of_mem a hi)
    have hhalf : 2 * M / 2 = M := by omega
    simp only [List.foldl_cons]
    by_cases hrem : rem = 0
    · simp only [greedyPairStep, hrem, ↓reduceIte]
      refine ih cur 0 htl hnot ?_
      rcases hblk with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (fun h => h2 (List.mem_cons_of_mem a h))
    · by_cases hfree : a ∉ cur ∧ a + M ∉ cur
      · have hstep : greedyPairStep (2 * M) (cur, rem) a =
            (insert a (insert (a + M) cur), rem - 1) := by
          simp [greedyPairStep, hrem, hhalf, hfree]
        rw [hstep]
        have hxa : x ≠ a := by
          intro h
          subst h
          rcases hblk with h1 | h2
          · exact hfree.2 h1
          · exact h2 List.mem_cons_self
        have hnot' : x ∉ insert a (insert (a + M) cur) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hxa, by omega, hnot⟩
        have hblk' : x + M ∈ insert a (insert (a + M) cur) ∨ x ∉ tl := by
          rcases hblk with h1 | h2
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
          · exact Or.inr (fun h => h2 (List.mem_cons_of_mem a h))
        exact ih _ (rem - 1) htl hnot' hblk'
      · have hstep : greedyPairStep (2 * M) (cur, rem) a = (cur, rem) := by
          simp [greedyPairStep, hrem, hhalf, hfree]
        rw [hstep]
        refine ih cur rem htl hnot ?_
        rcases hblk with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (fun h => h2 (List.mem_cons_of_mem a h))

private lemma oddCandidate_eq_union_pairs {q t k : ℕ} (hq : 0 < q) (hk : k < 2 * q) :
    let T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
    let b₁ : ℕ := if k < q then k + q else k - q
    let b₂ : ℕ := if k < q then k + 2 * q else k + q
    let free : Finset ℕ := ((Finset.range (3 * q)).erase k).erase b₁ |>.erase b₂
    free.card = 3 * q - 3 ∧
      ∀ (P : Finset ℕ), P ⊆ free → P.card = t →
        (∀ x ∈ P, ∀ y ∈ free, y < x → y ∈ P) →
        oddCandidate (6 * q) (2 * t + 3) k = T ∪ P ∪ P.image (fun i => i + 3 * q) := by
  intro T b₁ b₂ free
  have hkb₁ : k ≠ b₁ := by dsimp [b₁]; split_ifs <;> omega
  have hkb₂ : k ≠ b₂ := by dsimp [b₂]; split_ifs <;> omega
  have hb₁b₂ : b₁ ≠ b₂ := by dsimp [b₁, b₂]; split_ifs <;> omega
  have hk_lt : k < 3 * q := by omega
  have hb₁_lt : b₁ < 3 * q := by dsimp [b₁]; split_ifs <;> omega
  have hb₂_lt : b₂ < 3 * q := by dsimp [b₂]; split_ifs <;> omega
  have hmem_free : ∀ i : ℕ, i ∈ free ↔ i < 3 * q ∧ i ≠ k ∧ i ≠ b₁ ∧ i ≠ b₂ := by
    intro i
    simp only [free, Finset.mem_erase, Finset.mem_range]
    tauto
  have hfree_iff : ∀ i < 3 * q, i ∈ free ↔ i ∉ T ∧ i + 3 * q ∉ T := by
    intro i hi
    rw [hmem_free]
    simp only [T, Finset.mem_insert, Finset.mem_singleton, b₁, b₂]
    split_ifs <;> constructor <;> (intro h; omega)
  have hfree_card : free.card = 3 * q - 3 := by
    have h1 : k ∈ Finset.range (3 * q) := Finset.mem_range.mpr hk_lt
    have h2 : b₁ ∈ (Finset.range (3 * q)).erase k :=
      Finset.mem_erase.mpr ⟨hkb₁.symm, Finset.mem_range.mpr hb₁_lt⟩
    have h3 : b₂ ∈ ((Finset.range (3 * q)).erase k).erase b₁ :=
      Finset.mem_erase.mpr ⟨hb₁b₂.symm,
        Finset.mem_erase.mpr ⟨hkb₂.symm, Finset.mem_range.mpr hb₂_lt⟩⟩
    simp only [free, Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2,
      Finset.card_erase_of_mem h1, Finset.card_range]
    omega
  refine ⟨hfree_card, ?_⟩
  intro P hPsub hPcard hPdown
  have hgen : ∀ m ≤ 3 * q,
      let Pm := P.filter (fun i => i < m)
      (List.range m).foldl (greedyPairStep (6 * q)) (T, t) =
        (T ∪ Pm ∪ Pm.image (fun i => i + 3 * q), t - Pm.card) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < 3 * q := by omega
      set Pm := P.filter (fun i => i < m)
      set Pms := P.filter (fun i => i < m + 1)
      have hih : (List.range m).foldl (greedyPairStep (6 * q)) (T, t) =
          (T ∪ Pm ∪ Pm.image (fun i => i + 3 * q), t - Pm.card) := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hih]
      set cur := T ∪ Pm ∪ Pm.image (fun i => i + 3 * q)
      have hhalf : 6 * q / 2 = 3 * q := by omega
      have hcur_free : (m ∉ cur ∧ m + 3 * q ∉ cur) ↔ m ∈ free := by
        rw [hfree_iff m hm_lt]
        simp only [cur, Pm, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (Or.inl (Or.inl h)), fun h => h2 (Or.inl (Or.inl h))⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rintro ((hT | ⟨_, hlt⟩) | ⟨a, ⟨_, _⟩, ha⟩)
            · exact h1 hT
            · omega
            · omega
          · rintro ((hT | ⟨_, hlt⟩) | ⟨a, ⟨_, hlt⟩, ha⟩)
            · exact h2 hT
            · omega
            · omega
      by_cases hmP : m ∈ P
      · have hPms : Pms = insert m Pm := by
          ext x
          simp only [Pms, Pm, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | h
            · exact Or.inl rfl
            · exact Or.inr ⟨hxP, h⟩
          · rintro (rfl | ⟨hxP, hlt⟩)
            · exact ⟨hmP, by omega⟩
            · exact ⟨hxP, by omega⟩
        have hmnotPm : m ∉ Pm := by simp [Pm]
        have hlt_t : Pm.card < t := by
          rw [← hPcard]
          exact Finset.card_lt_card
            ⟨Finset.filter_subset _ P, fun hsub => hmnotPm (hsub hmP)⟩
        have hrem : t - Pm.card ≠ 0 := by omega
        have hmfree : m ∉ cur ∧ m + 3 * q ∉ cur := hcur_free.mpr (hPsub hmP)
        have hstep : greedyPairStep (6 * q) (cur, t - Pm.card) m =
            (insert m (insert (m + 3 * q) cur), t - Pm.card - 1) := by
          simp [greedyPairStep, hrem, hhalf, hmfree]
        dsimp only
        rw [hstep, hPms, Finset.card_insert_of_notMem hmnotPm]
        refine Prod.ext ?_ (by omega)
        ext x
        simp only [cur, Finset.image_insert, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro (rfl | rfl | (hT | hPm) | himg)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl hT)
          · exact Or.inl (Or.inr (Or.inr hPm))
          · exact Or.inr (Or.inr himg)
        · rintro ((hT | (rfl | hPm)) | (rfl | himg))
          · exact Or.inr (Or.inr (Or.inl (Or.inl hT)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (Or.inr hPm)))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr himg))
      · have hPms : Pms = Pm := by
          ext x
          simp only [Pms, Pm, Finset.mem_filter]
          constructor
          · rintro ⟨hxP, hlt⟩
            refine ⟨hxP, ?_⟩
            by_contra hge
            have : x = m := by omega
            exact hmP (this ▸ hxP)
          · rintro ⟨hxP, hlt⟩
            exact ⟨hxP, by omega⟩
        rw [hPms]
        by_cases hmf : m ∈ free
        · have hsubP : P ⊆ Pm := by
            intro x hxP
            rw [Finset.mem_filter]
            refine ⟨hxP, ?_⟩
            by_contra hge
            have hlt : m < x := lt_of_le_of_ne (by omega) (fun h => hmP (h ▸ hxP))
            exact hmP (hPdown x hxP m hmf hlt)
          have hcardeq : Pm.card = t := by
            have heqP : Pm = P := Finset.Subset.antisymm (Finset.filter_subset _ P) hsubP
            rw [heqP, hPcard]
          have hrem0 : t - Pm.card = 0 := by omega
          simp [greedyPairStep, hrem0, cur]
        · have hnotfree : ¬ (m ∉ cur ∧ m + 3 * q ∉ cur) := fun h => hmf (hcur_free.mp h)
          by_cases hrem0 : t - Pm.card = 0
          · simp [greedyPairStep, hrem0, cur]
          · dsimp only
            rw [greedyPairStep, if_neg hrem0, hhalf, if_neg hnotfree]
  have h3q := hgen (3 * q) le_rfl
  have hPfilt : P.filter (fun i => i < 3 * q) = P := by
    rw [Finset.filter_eq_self]
    intro x hx
    exact (hmem_free x).mp (hPsub hx) |>.1
  rw [hPfilt] at h3q
  unfold oddCandidate
  have hd1 : 6 * q / 2 = 3 * q := by omega
  have hd2 : 6 * q / 3 = 2 * q := by omega
  have hd3 : 2 * (2 * q) = 4 * q := by ring
  have hd4 : (2 * t + 3 - 3) / 2 = t := by omega
  rw [hd1, hd2, hd3, hd4, h3q]

/-- For every positive `n` divisible by `6`, every odd `m ∈ {2, ..., n - 2}`, and every
`k < n / 3`, the greedy set `oddCandidate n m k` is feasible. -/
theorem oddCandidate_isFeasible {n m k : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) (hk : k < n / 3) :
    IsFeasible n m (oddCandidate n m k) := by
  rcases h6 with ⟨q, rfl⟩
  have hq : 0 < q := by omega
  have hm3 : 3 ≤ m := by
    rcases hmo with ⟨t, rfl⟩
    omega
  rcases hmo with ⟨t, hmt⟩
  have ht_eq : m = 2 * (t - 1) + 3 := by omega
  set s := t - 1
  rw [ht_eq]
  have hs : s ≤ 3 * q - 3 := by omega
  have hk' : k < 2 * q := by omega
  set M := 3 * q
  have h6q : 6 * q = 2 * M := by dsimp [M]; ring
  set T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
  have hTcard : T.card = 3 := by
    have h1 : k ∉ ({k + 2 * q, k + 4 * q} : Finset ℕ) := by simp; omega
    have h2 : k + 2 * q ∉ ({k + 4 * q} : Finset ℕ) := by simp; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hTsub : T ⊆ Finset.range (2 * M) := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hTsum : ∑ x ∈ T, zeta (2 * M) x = 0 := by
    have h1 : k ∉ ({k + 2 * q, k + 4 * q} : Finset ℕ) := by simp; omega
    have h2 : k + 2 * q ∉ ({k + 4 * q} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    have h3 : 2 * M = 3 * (2 * q) := by dsimp [M]; ring
    have h4 : 4 * q = 2 * (2 * q) := by ring
    rw [h3, h4, ← add_assoc]
    exact zeta_triangle_sum (by omega) k
  have hcnt : ((List.range M).filter (fun i => i ∉ T ∧ i + M ∉ T)).length ≥ s := by
    set b₁ : ℕ := if k < q then k + q else k - q
    set b₂ : ℕ := if k < q then k + 2 * q else k + q
    set free : Finset ℕ := ((Finset.range M).erase k).erase b₁ |>.erase b₂
    have hfcard : free.card = 3 * q - 3 :=
      (oddCandidate_eq_union_pairs (t := s) hq hk').1
    set lfilt := (List.range M).filter (fun i => i ∉ T ∧ i + M ∉ T)
    have hsubf : free.card ≤ lfilt.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_le_card fun i hi => ?_
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      have hi' : i ≠ b₂ ∧ i ≠ b₁ ∧ i ≠ k ∧ i < M := by
        simpa only [free, Finset.mem_erase, Finset.mem_range] using hi
      have hok : i ∉ T ∧ i + M ∉ T := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        dsimp only [b₁, b₂] at hi'
        split_ifs at hi' <;> omega
      exact ⟨hi'.2.2.2, by simpa using hok⟩
    omega
  have hinv := foldl_greedyPairStep_invariant (M := M) (by omega) (List.range M) T s
    (fun i hi => List.mem_range.mp hi) List.nodup_range hTsub hTsum
  have hrem0 : ((List.range M).foldl (greedyPairStep (2 * M)) (T, s)).2 = 0 :=
    hinv.2.2.2.2 hcnt
  have hodd_eq : oddCandidate (6 * q) (2 * s + 3) k =
      ((List.range M).foldl (greedyPairStep (2 * M)) (T, s)).1 := by
    unfold oddCandidate
    have hd1 : 6 * q / 2 = M := by dsimp [M]; omega
    have hd2 : 6 * q / 3 = 2 * q := by omega
    have hd3 : 2 * (2 * q) = 4 * q := by ring
    have hd4 : (2 * s + 3 - 3) / 2 = s := by omega
    rw [hd1, hd2, hd3, hd4, h6q]
  rw [hodd_eq, h6q]
  refine ⟨hinv.2.1, ?_, hinv.2.2.2.1⟩
  have hcard := hinv.2.2.1
  rw [hrem0, hTcard] at hcard
  omega

/-- Universal `n / 3` prefix obstruction for `oddCandidate`: for every positive `n` divisible by
`6`, every `m`, and every `k < n / 3`, `oddCandidate n m k` omits at least one index `< n / 3`. -/
theorem oddCandidate_not_range_third_subset {n m k : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hk : k < n / 3) :
    ∃ j < n / 3, j ∉ oddCandidate n m k := by
  rcases h6 with ⟨q, rfl⟩
  have hq : 0 < q := by omega
  have hk' : k < 2 * q := by omega
  set j : ℕ := if k < q then k + q else k - q
  have hj_lt : j < 2 * q := by dsimp [j]; split_ifs <;> omega
  refine ⟨j, by omega, ?_⟩
  set T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
  have hj_not : j ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, j]
    split_ifs <;> omega
  have hj_blk : j + 3 * q ∈ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, j]
    split_ifs with h
    · right; right; omega
    · right; left; omega
  have hodd_eq : oddCandidate (6 * q) m k =
      ((List.range (3 * q)).foldl (greedyPairStep (2 * (3 * q))) (T, (m - 3) / 2)).1 := by
    unfold oddCandidate
    have hd1 : 6 * q / 2 = 3 * q := by omega
    have hd2 : 6 * q / 3 = 2 * q := by omega
    have hd3 : 2 * (2 * q) = 4 * q := by ring
    have hd4 : 6 * q = 2 * (3 * q) := by ring
    rw [hd1, hd2, hd3, hd4]
  rw [hodd_eq]
  exact foldl_greedyPairStep_notMem (M := 3 * q) (by omega) (List.range (3 * q)) T ((m - 3) / 2)
    (fun i hi => List.mem_range.mp hi) hj_not (Or.inl hj_blk)

private lemma indLexLt_of_range_subset {n j : ℕ} {A B : Finset ℕ}
    (hj : j < n) (hjA : j ∉ A) (hB : Finset.range (j + 1) ⊆ B) :
    IndLexLt n A B := by
  have hex : ∃ r < j + 1, r ∉ A := ⟨j, by omega, hjA⟩
  let r := Nat.find hex
  have hr_spec : r < j + 1 ∧ r ∉ A := Nat.find_spec hex
  refine ⟨r, by omega, ?_, hr_spec.2, hB (Finset.mem_range.mpr hr_spec.1)⟩
  intro i hi
  have hiA : i ∈ A := by
    by_contra hni
    exact Nat.find_min hex hi ⟨by omega, hni⟩
  have hiB : i ∈ B := hB (Finset.mem_range.mpr (by omega))
  exact ⟨fun _ => hiB, fun _ => hiA⟩

/-- The `23`-element exponent set `E23 ⊆ {0, ..., 133}` whose `210`-th roots of unity sum to `0`,
violating the `2 * 210 / 3 = 140` equilateral-triangle span barrier by `7` indices. -/
def E23 : Finset ℕ :=
  {0, 2, 3, 4, 5, 7, 8, 9, 11, 34, 41, 73, 92, 95, 99, 122, 124, 125, 126, 128, 129, 131, 133}

/-- `E23` has exact cardinality `23`. -/
theorem card_E23 : E23.card = 23 := by
  unfold E23
  norm_num

/-- `0` lies in `E23`. -/
theorem zero_mem_E23 : 0 ∈ E23 := by
  simp [E23]

/-- `133` lies in `E23`. -/
theorem mem_133_E23 : 133 ∈ E23 := by
  simp [E23]

/-- Every element of `E23` is at most `133`. -/
theorem mem_E23_le : ∀ e ∈ E23, e ≤ 133 := by
  intro e he
  simp only [E23, Finset.mem_insert, Finset.mem_singleton] at he
  omega

/-- Exact four-term polynomial identity in `ℤ[X]` expressing `∑ e ∈ E23, X ^ e` as an explicit
combination of the alternating prime-order factors `1 - X^35 + X^70`,
`1 - X^21 + X^42 - X^63 + X^84`, `1 - X^15 + X^30 - X^45 + X^60 - X^75 + X^90`, and `1 + X^105`,
all of which vanish at `exp(2πi / 210)`. -/
theorem poly_E23_identity :
    ∑ e ∈ E23, (Polynomial.X : Polynomial ℤ) ^ e =
      (1 + Polynomial.X ^ 3 + Polynomial.X ^ 9 - Polynomial.X ^ 21 - Polynomial.X ^ 24 +
          Polynomial.X ^ 29) *
        (1 - Polynomial.X ^ 35 + Polynomial.X ^ 70) +
      (Polynomial.X ^ 5 + Polynomial.X ^ 7 + Polynomial.X ^ 11 - Polynomial.X ^ 14 -
          Polynomial.X ^ 20) *
        (1 - Polynomial.X ^ 21 + Polynomial.X ^ 42 - Polynomial.X ^ 63 + Polynomial.X ^ 84) +
      (Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 8 + Polynomial.X ^ 14) *
        (1 - Polynomial.X ^ 15 + Polynomial.X ^ 30 - Polynomial.X ^ 45 + Polynomial.X ^ 60 -
          Polynomial.X ^ 75 + Polynomial.X ^ 90) +
      (Polynomial.X ^ 17 + Polynomial.X ^ 19 + Polynomial.X ^ 20 + Polynomial.X ^ 21 +
          Polynomial.X ^ 23 + Polynomial.X ^ 24 + Polynomial.X ^ 26 + Polynomial.X ^ 28) *
        (1 + Polynomial.X ^ 105) := by
  unfold E23
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  ring

/-- The `210`-th roots of unity indexed by `E23` sum to `0`, and so do all `d`-dilations in order
`210 * d` for every `d ≥ 1`. -/
theorem sum_E23_zeta_mul_eq_zero {d : ℕ} (hd : 0 < d) :
    ∑ e ∈ E23, zeta (210 * d) (d * e) = 0 := by
  have hred : ∀ e : ℕ, zeta (210 * d) (d * e) = zeta 210 1 ^ e := by
    intro e
    rw [zeta_mul_cancel_right hd, zeta_eq_pow]
  simp_rw [hred]
  set z : ℂ := zeta 210 1
  have hz3 : 1 - z ^ 35 + z ^ 70 = 0 := by
    have h := alt_geom_zeta_eq_zero (M := 105) (p := 3) (s := 35) (by norm_num) ⟨1, by ring⟩
      (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [zeta_zero] at h
    simp_rw [zeta_eq_pow 210 (_ * _)] at h
    dsimp [z]
    linear_combination h
  have hz5 : 1 - z ^ 21 + z ^ 42 - z ^ 63 + z ^ 84 = 0 := by
    have h := alt_geom_zeta_eq_zero (M := 105) (p := 5) (s := 21) (by norm_num) ⟨2, by ring⟩
      (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [zeta_zero] at h
    simp_rw [zeta_eq_pow 210 (_ * _)] at h
    dsimp [z]
    linear_combination h
  have hz7 : 1 - z ^ 15 + z ^ 30 - z ^ 45 + z ^ 60 - z ^ 75 + z ^ 90 = 0 := by
    have h := alt_geom_zeta_eq_zero (M := 105) (p := 7) (s := 15) (by norm_num) ⟨3, by ring⟩
      (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [zeta_zero] at h
    simp_rw [zeta_eq_pow 210 (_ * _)] at h
    dsimp [z]
    linear_combination h
  have hz2 : 1 + z ^ 105 = 0 := by
    have h : z ^ 105 = -1 := by
      dsimp [z]
      rw [← zeta_eq_pow]
      exact zeta_half (M := 105) (by norm_num)
    linear_combination h
  have heval := congrArg (Polynomial.aeval z) poly_E23_identity
  simp only [map_sum, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X] at heval
  rw [heval, hz3, hz5, hz7, hz2]
  ring

/-- The explicit `(n, m) = (210, 187)` counterexample `Finset.range 210 \ E23.image (76 + ·)`,
containing all `76` initial indices `0, 1, ..., 75`. -/
def counterexample210 : Finset ℕ :=
  Finset.range 210 \ E23.image (fun e => 76 + e)

/-- `counterexample210` is feasible for `(n, m) = (210, 187)`. -/
theorem counterexample210_isFeasible : IsFeasible 210 187 counterexample210 := by
  unfold counterexample210
  set B : Finset ℕ := E23.image (fun e => 76 + e)
  have hBsub : B ⊆ Finset.range 210 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    have hle := mem_E23_le e he
    exact Finset.mem_range.mpr (by omega)
  have hBcard : B.card = 23 := by
    rw [Finset.card_image_of_injective E23 (fun a b hab => by omega), card_E23]
  have hBsum : ∑ k ∈ B, zeta 210 k = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    simp_rw [zeta_add, ← Finset.mul_sum]
    have h0 := sum_E23_zeta_mul_eq_zero (d := 1) (by norm_num)
    simp only [mul_one, one_mul] at h0
    rw [h0, mul_zero]
  refine ⟨Finset.sdiff_subset, ?_, sum_sdiff_zeta_eq_zero (by norm_num) hBsub hBsum⟩
  rw [Finset.card_sdiff_of_subset hBsub, Finset.card_range, hBcard]

/-- `counterexample210` starts with `76` consecutive leading ones `{0, 1, ..., 75}` (and omits
`76`). -/
theorem range_76_subset_counterexample210 :
    Finset.range 76 ⊆ counterexample210 ∧ 76 ∉ counterexample210 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hlt : x < 76 := Finset.mem_range.mp hx
    rw [counterexample210, Finset.mem_sdiff]
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨e, -, heq⟩
    omega
  · rw [counterexample210, Finset.mem_sdiff]
    intro h
    exact h.2 (Finset.mem_image.mpr ⟨0, zero_mem_E23, by omega⟩)

/-- `counterexample210` is strictly lexicographically larger than every `oddCandidate 210 187 k`
with `k < 70`. -/
theorem counterexample210_strictly_beats_all {k : ℕ} (hk : k < 70) :
    IndLexLt 210 (oddCandidate 210 187 k) counterexample210 := by
  rcases oddCandidate_not_range_third_subset (n := 210) (m := 187) (k := k)
      (by norm_num) ⟨35, by norm_num⟩ (by omega) with ⟨j, hj, hjnot⟩
  have hsub : Finset.range (j + 1) ⊆ counterexample210 :=
    (Finset.range_mono (by omega)).trans range_76_subset_counterexample210.1
  exact indLexLt_of_range_subset (by omega) hjnot hsub

/-- Infinite family with `(38 / 105) * n` leading ones: for every `d ≥ 1`, at `n = 210 * d` and
odd cardinality `m = 210 * d - 23`, the set `range (210 * d) \ E23.image (76 * d + d * ·)` is
feasible, contains `range (76 * d)`, and strictly beats every `oddCandidate n m k` (`k < 70 * d`).
-/
theorem infinite_family_210_dvd_max_prefix {d : ℕ} (hd : 0 < d) :
    let B : Finset ℕ := E23.image (fun e => 76 * d + d * e)
    let A : Finset ℕ := Finset.range (210 * d) \ B
    IsFeasible (210 * d) (210 * d - 23) A ∧
      Finset.range (76 * d) ⊆ A ∧
      ∀ k < 70 * d, IndLexLt (210 * d) (oddCandidate (210 * d) (210 * d - 23) k) A := by
  intro B A
  have hinj : Function.Injective (fun e : ℕ => 76 * d + d * e) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hab)
  have hBsub : B ⊆ Finset.range (210 * d) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    have hle := mem_E23_le e he
    exact Finset.mem_range.mpr (by nlinarith)
  have hBcard : B.card = 23 := by
    rw [Finset.card_image_of_injective E23 hinj, card_E23]
  have hBsum : ∑ k ∈ B, zeta (210 * d) k = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    simp_rw [zeta_add, ← Finset.mul_sum, sum_E23_zeta_mul_eq_zero hd, mul_zero]
  have hfeas : IsFeasible (210 * d) (210 * d - 23) A := by
    refine ⟨Finset.sdiff_subset, ?_, sum_sdiff_zeta_eq_zero (by omega) hBsub hBsum⟩
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_range, hBcard]
  have hpref : Finset.range (76 * d) ⊆ A := by
    intro x hx
    have hlt : x < 76 * d := Finset.mem_range.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨e, -, heq⟩
    omega
  refine ⟨hfeas, hpref, ?_⟩
  intro k hk
  rcases oddCandidate_not_range_third_subset (n := 210 * d) (m := 210 * d - 23) (k := k)
      (by omega) ⟨35 * d, by ring⟩ (by omega) with ⟨j, hj, hjnot⟩
  exact indLexLt_of_range_subset (by omega) hjnot
    ((Finset.range_mono (by omega)).trans hpref)

/-- The `17` indices `r ∈ {70, ..., 104}` whose antipodal pair `{r, r + 105}` intersects
`75 + E23`. -/
private def hits75 : Finset ℕ :=
  {75, 77, 78, 79, 80, 82, 83, 84, 86, 92, 94, 95, 96, 98, 99, 101, 103}

private lemma card_hits75 : hits75.card = 17 := by
  unfold hits75
  norm_num

private lemma hits75_subset : hits75 ⊆ Finset.Ico 70 105 := by
  intro r hr
  simp only [hits75, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [Finset.mem_Ico]
  omega

private lemma mem_hits75_of_collision {r e : ℕ} (hr : r ∈ Finset.Ico 70 105) (he : e ∈ E23)
    (hcol : r = 75 + e ∨ r + 105 = 75 + e) : r ∈ hits75 := by
  rw [Finset.mem_Ico] at hr
  simp only [E23, hits75, Finset.mem_insert, Finset.mem_singleton] at he ⊢
  omega

/-- Infinite two-parameter counterexample family: for every `d ≥ 1` (`n = 210 * d`) and every odd
cardinality `m` with `140 * d + 11 ≤ m ≤ 210 * d - 23` (comprising `35 * d - 16` consecutive odd
values, and all `19` odd values `m ∈ {151, 153, ..., 187}` when `n = 210`), there exists a feasible
set `A` containing `Finset.range (70 * d)` and strictly lexicographically larger than every
`oddCandidate (210 * d) m k` (`k < 70 * d`). -/
theorem infinite_family_210_dvd_odd_range {d m : ℕ} (hd : 0 < d) (hmo : Odd m)
    (hlo : 140 * d + 11 ≤ m) (hhi : m ≤ 210 * d - 23) :
    ∃ A : Finset ℕ, IsFeasible (210 * d) m A ∧
      Finset.range (70 * d) ⊆ A ∧
      ∀ k < 70 * d, IndLexLt (210 * d) (oddCandidate (210 * d) m k) A := by
  set s : ℕ := (210 * d - 23 - m) / 2
  have hm_eq : m = 210 * d - 23 - 2 * s := by
    rcases hmo with ⟨u, rfl⟩
    omega
  have hs_le : s ≤ 35 * d - 17 := by omega
  set B : Finset ℕ := E23.image (fun e => 75 * d + d * e)
  set blocked : Finset ℕ := hits75.image (fun r => d * r)
  set free : Finset ℕ := Finset.Ico (70 * d) (105 * d) \ blocked
  have hblk_sub : blocked ⊆ Finset.Ico (70 * d) (105 * d) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hr' := Finset.mem_Ico.mp (hits75_subset hr)
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  have hblk_card : blocked.card = 17 := by
    rw [Finset.card_image_of_injective hits75 (fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab),
      card_hits75]
  have hfree_card : free.card = 35 * d - 17 := by
    rw [Finset.card_sdiff_of_subset hblk_sub, Nat.card_Ico, hblk_card]
    omega
  rcases Finset.exists_subset_card_eq (show s ≤ free.card by omega) with ⟨P, hPsub, hPcard⟩
  set P' : Finset ℕ := P.image (fun i => i + 105 * d)
  have hfree_disj : ∀ i ∈ free, i ∉ B ∧ i + 105 * d ∉ B := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiIco, hinot⟩
    rw [Finset.mem_Ico] at hiIco
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, he, heq⟩
      have hi_eq : i = d * (75 + e) := by nlinarith
      have hrIco : 75 + e ∈ Finset.Ico 70 105 := Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
      have hhit := mem_hits75_of_collision hrIco he (Or.inl rfl)
      exact hinot (Finset.mem_image.mpr ⟨75 + e, hhit, hi_eq.symm⟩)
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, he, heq⟩
      have he30 : 30 ≤ e := by nlinarith
      have hi_eq : i = d * (e - 30) := by
        have : i + 105 * d = d * (75 + e) := by nlinarith
        have hsub : 75 + e = (e - 30) + 105 := by omega
        rw [hsub, mul_add] at this
        nlinarith
      have hrIco : e - 30 ∈ Finset.Ico 70 105 := Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
      have hhit := mem_hits75_of_collision hrIco he (Or.inr (by omega))
      exact hinot (Finset.mem_image.mpr ⟨e - 30, hhit, hi_eq.symm⟩)
  have hPB : Disjoint B P := by
    rw [Finset.disjoint_right]
    intro i hi
    exact (hfree_disj i (hPsub hi)).1
  have hP'B : Disjoint B P' := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (hfree_disj i (hPsub hi)).2
  have hPP' : Disjoint P P' := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    intro hxP
    have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hi)).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hxP)).1
    omega
  set C : Finset ℕ := B ∪ (P ∪ P')
  have hinjB : Function.Injective (fun e : ℕ => 75 * d + d * e) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hab)
  have hCsub : C ⊆ Finset.range (210 * d) := by
    intro x hx
    simp only [C, P', Finset.mem_union, Finset.mem_image] at hx
    rw [Finset.mem_range]
    rcases hx with hxB | hxP | ⟨i, hi, rfl⟩
    · rcases Finset.mem_image.mp hxB with ⟨e, he, rfl⟩
      have hle := mem_E23_le e he
      nlinarith
    · have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hxP)).1
      omega
    · have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hi)).1
      omega
  have hCcard : C.card = 23 + 2 * s := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hPB, hP'B⟩),
      Finset.card_union_of_disjoint hPP', Finset.card_image_of_injective E23 hinjB, card_E23,
      Finset.card_image_of_injective P (fun a b hab => by omega), hPcard]
    ring
  have hCsum : ∑ k ∈ C, zeta (210 * d) k = 0 := by
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hPB, hP'B⟩),
      Finset.sum_union hPP']
    have hBsum : ∑ k ∈ B, zeta (210 * d) k = 0 := by
      rw [Finset.sum_image (fun a _ b _ hab => hinjB hab)]
      simp_rw [zeta_add, ← Finset.mul_sum, sum_E23_zeta_mul_eq_zero hd, mul_zero]
    have hP'sum : ∑ k ∈ P', zeta (210 * d) k = -∑ k ∈ P, zeta (210 * d) k := by
      rw [Finset.sum_image (fun a _ b _ hab => by omega), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h210 : 210 * d = 2 * (105 * d) := by ring
      rw [h210, zeta_add_half (by omega)]
    rw [hBsum, hP'sum, add_neg_cancel, zero_add]
  refine ⟨Finset.range (210 * d) \ C, ?_, ?_, ?_⟩
  · refine ⟨Finset.sdiff_subset, ?_, sum_sdiff_zeta_eq_zero (by omega) hCsub hCsum⟩
    rw [Finset.card_sdiff_of_subset hCsub, Finset.card_range, hCcard]
    omega
  · intro x hx
    have hlt : x < 70 * d := Finset.mem_range.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp only [C, P', Finset.mem_union, Finset.mem_image]
    rintro (hxB | hxP | ⟨i, hi, rfl⟩)
    · rcases Finset.mem_image.mp hxB with ⟨e, -, heq⟩
      omega
    · have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hxP)).1
      omega
    · omega
  · intro k hk
    rcases oddCandidate_not_range_third_subset (n := 210 * d) (m := m) (k := k)
        (by omega) ⟨35 * d, by ring⟩ (by omega) with ⟨j, hj, hjnot⟩
    refine indLexLt_of_range_subset (by omega) hjnot ?_
    intro x hx
    have hlt : x < 70 * d := by
      have := Finset.mem_range.mp hx
      omega
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp only [C, P', Finset.mem_union, Finset.mem_image]
    rintro (hxB | hxP | ⟨i, hi, rfl⟩)
    · rcases Finset.mem_image.mp hxB with ⟨e, -, heq⟩
      omega
    · have h1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hPsub hxP)).1
      omega
    · omega

/-! ## Section 2: Universal even-`m` unique lexicographic optimality over `[0, 1]^n` -/

/-- A continuous weight vector `a : Fin n → ℝ` is fractionally feasible of total weight `w` if
`0 ≤ a_k ≤ 1`, `∑_k a_k = w`, and `∑_k a_k exp(2πi k / n) = 0`. -/
def IsFracFeasible (n : ℕ) (w : ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, 0 ≤ a k ∧ a k ≤ 1) ∧
    (∑ k : Fin n, a k = w) ∧
    (∑ k : Fin n, (a k : ℂ) * zeta n k.val = 0)

/-- Left-to-right lexicographic order on continuous vectors `a, b : Fin n → ℝ`. -/
def FracLexLe {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  a = b ∨ ∃ j : Fin n, (∀ i : Fin n, i < j → a i = b i) ∧ a j < b j

/-- The `{0, 1}`-valued indicator vector in `Fin n → ℝ` of a finite set `A : Finset ℕ`. -/
def indVec (n : ℕ) (A : Finset ℕ) (k : Fin n) : ℝ :=
  if k.val ∈ A then 1 else 0

private lemma isFracFeasible_indVec {n m : ℕ} {A : Finset ℕ} (hA : IsFeasible n m A) :
    IsFracFeasible n (m : ℝ) (indVec n A) := by
  rcases hA with ⟨hsub, hcard, hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold indVec
    split_ifs <;> constructor <;> norm_num
  · unfold indVec
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun k : Fin n => k.val ∈ A)).card = A.card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro a ha
        exact ⟨⟨a, Finset.mem_range.mp (hsub ha)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          rfl⟩
    rw [hfilt, hcard]
  · have hsum_eq : ∑ k : Fin n, (indVec n A k : ℂ) * zeta n k.val = ∑ a ∈ A, zeta n a := by
      unfold indVec
      have h1 : ∑ k : Fin n, ((if k.val ∈ A then (1 : ℝ) else 0 : ℝ) : ℂ) * zeta n k.val =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ∈ A), zeta n k.val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro a ha
        exact ⟨⟨a, Finset.mem_range.mp (hsub ha)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          rfl⟩
    rw [hsum_eq, hsum]

private lemma indLexLe_of_fracLexLe {n : ℕ} {A B : Finset ℕ}
    (h : FracLexLe (indVec n A) (indVec n B)) : IndLexLe n A B := by
  rcases h with heq | ⟨j, hprev, hlt⟩
  · left
    intro i hi
    have := congrFun heq ⟨i, hi⟩
    simp only [indVec] at this
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all
  · right
    refine ⟨j.val, j.isLt, ?_, ?_, ?_⟩
    · intro i hi
      have := hprev ⟨i, lt_trans hi j.isLt⟩ (Fin.mk_lt_mk.mpr hi)
      simp only [indVec] at this
      by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all
    · simp only [indVec] at hlt
      intro h1
      rw [if_pos h1] at hlt
      split_ifs at hlt <;> linarith
    · simp only [indVec] at hlt
      by_contra h2
      rw [if_neg h2] at hlt
      split_ifs at hlt <;> linarith

private lemma rotated_cos_sum_eq_zero {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (hsum : ∑ k : Fin n, (a k : ℂ) * zeta n k.val = 0) (θ : ℝ) :
    ∑ k : Fin n, a k * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ) - θ) = 0 := by
  have hmul : (∑ k : Fin n, (a k : ℂ) * zeta n k.val) *
      Complex.exp (-(θ : ℂ) * Complex.I) = 0 := by
    rw [hsum, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.zero_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hexp : zeta n k.val * Complex.exp (-(θ : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / (n : ℝ) - θ : ℝ) : ℂ) * Complex.I) := by
    unfold zeta
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_assoc (a k : ℂ), hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

private lemma cos_gt_neg_cos_of_abs {φ α : ℝ} (hα0 : 0 ≤ α)
    (hlo : -(Real.pi - α) < φ) (hhi : φ < Real.pi - α) :
    -Real.cos α < Real.cos φ := by
  rw [← Real.cos_pi_sub]
  by_cases hφ : 0 ≤ φ
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ (by linarith) (by linarith)
  · rw [← Real.cos_neg φ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma cos_le_neg_cos_of_between {φ α : ℝ} (hα : α ≤ Real.pi)
    (hlo : Real.pi - α ≤ φ) (hhi : φ ≤ Real.pi + α) :
    Real.cos φ ≤ -Real.cos α := by
  rw [← Real.cos_pi_sub]
  by_cases hφ : φ ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hφ hlo
  · have heq : Real.cos φ = Real.cos (2 * Real.pi - φ) := by
      rw [← Real.cos_neg (2 * Real.pi - φ)]
      have : -(2 * Real.pi - φ) = φ - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
    rw [heq]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- Universal continuous even-`m` optimality: for every even `n ≥ 4` and every even
`m ∈ {2, ..., n - 2}`, the indicator vector of `evenCandidate n m` is the unique lexicographically
maximal element of the entire continuous feasible polytope
`{a : Fin n → ℝ | IsFracFeasible n m a}`. -/
theorem evenCandidate_unique_frac_lexMax {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) {a : Fin n → ℝ}
    (ha : IsFracFeasible n (m : ℝ) a) :
    FracLexLe a (indVec n (evenCandidate n m)) := by
  rcases hne with ⟨M, hM_eq⟩
  rcases hme with ⟨t, ht_eq⟩
  have hn2 : n = 2 * M := by omega
  have hm2t : m = 2 * t := by omega
  have hM : 2 ≤ M := by omega
  have ht1 : 1 ≤ t := by omega
  have htM : t < M := by omega
  set e := indVec n (evenCandidate n m)
  have he_val : ∀ k : Fin n,
      e k = if k.val < t ∨ (M ≤ k.val ∧ k.val < M + t) then 1 else 0 := by
    intro k
    simp only [e, indVec, evenCandidate, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have h1 : m / 2 = t := by omega
    have h2 : n / 2 = M := by omega
    rw [h1, h2]
  by_cases hpref : ∀ i : Fin n, i.val < t → a i = 1
  · left
    have hrot := rotated_cos_sum_eq_zero (by omega) ha.2.2
      (Real.pi * ((t : ℝ) - 1) / (n : ℝ))
    set v : Fin n → ℝ := fun k =>
      Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ) - Real.pi * ((t : ℝ) - 1) / (n : ℝ))
    set α : ℝ := Real.pi * ((t : ℝ) - 1) / (n : ℝ)
    set c : ℝ := -Real.cos α
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnr : (0 : ℝ) < (n : ℝ) := by positivity
    have htn : (t : ℝ) < (M : ℝ) := by exact_mod_cast htM
    have hnMr : (n : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hn2
    have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hα0 : 0 ≤ α := by
      dsimp [α]
      exact div_nonneg (mul_nonneg (le_of_lt hpi) (by linarith)) (le_of_lt hnr)
    have hαpi : α < Real.pi := by
      dsimp [α]
      rw [div_lt_iff₀ hnr]
      nlinarith
    set P : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < t)
    set S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => M ≤ k.val ∧ k.val < M + t)
    set R : Finset (Fin n) :=
      Finset.univ.filter (fun k : Fin n => t ≤ k.val ∧ ¬ (M ≤ k.val ∧ k.val < M + t))
    have hPS : Disjoint P S := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [P, S, Finset.mem_filter] at hk1 hk2
      omega
    have hPR : Disjoint P R := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [P, R, Finset.mem_filter] at hk1 hk2
      omega
    have hSR : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S, R, Finset.mem_filter] at hk1 hk2
      exact hk2.2.2 hk1.2
    have huniv : (Finset.univ : Finset (Fin n)) = P ∪ (S ∪ R) := by
      ext k
      simp only [P, S, R, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases h1 : k.val < t
      · exact Or.inl h1
      · right
        by_cases h2 : M ≤ k.val ∧ k.val < M + t
        · exact Or.inl h2
        · exact Or.inr ⟨by omega, h2⟩
    have hPcard : P.card = t := by
      refine Eq.trans ?_ (Finset.card_range t)
      refine Finset.card_bij (fun k _ => k.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro i hi
        have hilt := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
    have hScard : S.card = t := by
      refine Eq.trans ?_ (Finset.card_range t)
      refine Finset.card_bij (fun k _ => k.val - M) ?_ ?_ ?_
      · intro k hk
        have h := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro i hi
        have hilt : i < t := Finset.mem_range.mp hi
        exact ⟨⟨M + i, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    have hPv_Sv : ∑ k ∈ P, v k + ∑ k ∈ S, v k = 0 := by
      have hSv : ∑ k ∈ S, v k = ∑ k ∈ P, -v k := by
        refine Finset.sum_bij (fun k hk =>
          ⟨k.val - M, by have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          have h : M ≤ k.val ∧ k.val < M + t := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro k₁ hk₁ k₂ hk₂ h
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val h
          exact Fin.ext (by dsimp at hv; omega)
        · intro j hj
          have h : j.val < t := (Finset.mem_filter.mp hj).2
          have hjm : j.val + M < n := by omega
          exact ⟨⟨j.val + M, hjm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          dsimp [v]
          have hkr : (k.val : ℝ) = ((k.val - M : ℕ) : ℝ) + (M : ℝ) := by
            exact_mod_cast (show k.val = k.val - M + M by omega)
          have harg : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) - 1) / (n : ℝ) =
              (2 * Real.pi * ((k.val - M : ℕ) : ℝ) / (n : ℝ) -
                Real.pi * ((t : ℝ) - 1) / (n : ℝ)) + Real.pi := by
            rw [hkr, hnMr]
            field_simp
            ring
          rw [harg, Real.cos_add_pi]
      rw [hSv, Finset.sum_neg_distrib, add_neg_cancel]
    have hvS : ∀ k ∈ S, v k ≤ c := by
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have hklo : (M : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h.1
      have hkhi : (k.val : ℝ) ≤ (M : ℝ) + (t : ℝ) - 1 := by
        have : k.val + 1 ≤ M + t := h.2
        have hr : (k.val : ℝ) + 1 ≤ (M : ℝ) + (t : ℝ) := by exact_mod_cast this
        linarith
      apply cos_le_neg_cos_of_between (le_of_lt hαpi)
      · dsimp [α]
        have h1 : Real.pi - Real.pi * ((t : ℝ) - 1) / (n : ℝ) =
            (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) - 1)) / (n : ℝ) := by
          rw [hnMr]; field_simp
        rw [h1, ← sub_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hnr)
      · dsimp [α]
        have h1 : Real.pi + Real.pi * ((t : ℝ) - 1) / (n : ℝ) =
            (2 * Real.pi * ((M : ℝ) + (t : ℝ) - 1) - Real.pi * ((t : ℝ) - 1)) / (n : ℝ) := by
          rw [hnMr]; field_simp; ring
        rw [h1, ← sub_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hnr)
    have hvR : ∀ k ∈ R, c < v k := by
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      by_cases hkM : k.val < M
      · have hklo : (t : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h.1
        have hkhi : (k.val : ℝ) < (M : ℝ) := by exact_mod_cast hkM
        apply cos_gt_neg_cos_of_abs hα0
        · dsimp [α]
          have h1 : -(Real.pi - Real.pi * ((t : ℝ) - 1) / (n : ℝ)) =
              (Real.pi * ((t : ℝ) - 1) - 2 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          rw [h1, ← sub_div, div_lt_div_iff_of_pos_right hnr]
          nlinarith
        · dsimp [α]
          have h1 : Real.pi - Real.pi * ((t : ℝ) - 1) / (n : ℝ) =
              (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) - 1)) / (n : ℝ) := by
            rw [hnMr]; field_simp
          rw [h1, ← sub_div, div_lt_div_iff_of_pos_right hnr]
          nlinarith
      · have hklo : M + t ≤ k.val := by omega
        have hklor : (M : ℝ) + (t : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hklo
        have hkhir : (k.val : ℝ) < 2 * (M : ℝ) := by
          have : k.val < 2 * M := by omega
          exact_mod_cast this
        have hshift : v k = Real.cos
            (2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) - 1) / (n : ℝ) - 2 * Real.pi) := by
          dsimp [v]
          rw [Real.cos_sub_two_pi]
        rw [hshift]
        apply cos_gt_neg_cos_of_abs hα0
        · dsimp [α]
          have h1 : -(Real.pi - Real.pi * ((t : ℝ) - 1) / (n : ℝ)) =
              (Real.pi * ((t : ℝ) - 1) - 2 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          have h2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) - 1) / (n : ℝ) - 2 * Real.pi =
              (2 * Real.pi * (k.val : ℝ) - Real.pi * ((t : ℝ) - 1) -
                4 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]
            field_simp
            ring
          rw [h1, h2, div_lt_div_iff_of_pos_right hnr]
          nlinarith
        · dsimp [α]
          have h1 : Real.pi - Real.pi * ((t : ℝ) - 1) / (n : ℝ) =
              (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) - 1)) / (n : ℝ) := by
            rw [hnMr]; field_simp
          have h2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) - 1) / (n : ℝ) - 2 * Real.pi =
              (2 * Real.pi * (k.val : ℝ) - Real.pi * ((t : ℝ) - 1) -
                4 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]
            field_simp
            ring
          rw [h1, h2, div_lt_div_iff_of_pos_right hnr]
          nlinarith
    have hPa : ∑ k ∈ P, a k = (t : ℝ) := by
      calc ∑ k ∈ P, a k = ∑ _k ∈ P, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk => hpref k (Finset.mem_filter.mp hk).2
        _ = (t : ℝ) := by simp [hPcard]
    have hPav : ∑ k ∈ P, a k * v k = ∑ k ∈ P, v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hpref k (Finset.mem_filter.mp hk).2, one_mul]
    have hSR_sum : ∑ k ∈ S, (1 - a k) = ∑ k ∈ R, a k := by
      have htot := ha.2.1
      rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hPS, hPR⟩),
        Finset.sum_union hSR, hPa, hm2t] at htot
      push_cast at htot
      rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      linarith
    have hdiff : ∑ k ∈ S, (1 - a k) * (c - v k) + ∑ k ∈ R, a k * (v k - c) = 0 := by
      have hr : ∑ k : Fin n, a k * v k = 0 := hrot
      rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hPS, hPR⟩),
        Finset.sum_union hSR, hPav] at hr
      have h1 : ∑ k ∈ S, (1 - a k) * (c - v k) =
          c * ∑ k ∈ S, (1 - a k) - ∑ k ∈ S, v k + ∑ k ∈ S, a k * v k := by
        have : ∀ k ∈ S, (1 - a k) * (c - v k) = c * (1 - a k) - v k + a k * v k :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have h2 : ∑ k ∈ R, a k * (v k - c) = ∑ k ∈ R, a k * v k - c * ∑ k ∈ R, a k := by
        have : ∀ k ∈ R, a k * (v k - c) = a k * v k - c * a k := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h2, hSR_sum]
      linarith
    have hS_nonneg : 0 ≤ ∑ k ∈ S, (1 - a k) * (c - v k) :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (by linarith [(ha.1 k).2]) (by linarith [hvS k hk])
    have hR_nonneg : ∀ k ∈ R, 0 ≤ a k * (v k - c) := fun k hk =>
      mul_nonneg (ha.1 k).1 (le_of_lt (sub_pos.mpr (hvR k hk)))
    have hR_zero : ∑ k ∈ R, a k * (v k - c) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hR_nonneg)
    have haR : ∀ k ∈ R, a k = 0 := by
      intro k hk
      have hkz := (Finset.sum_eq_zero_iff_of_nonneg hR_nonneg).mp hR_zero k hk
      exact (mul_eq_zero.mp hkz).resolve_right (ne_of_gt (sub_pos.mpr (hvR k hk)))
    have hS1_zero : ∑ k ∈ S, (1 - a k) = 0 := by
      rw [hSR_sum]
      exact Finset.sum_eq_zero haR
    have haS : ∀ k ∈ S, a k = 1 := by
      intro k hk
      have hkz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => show 0 ≤ 1 - a j by linarith [(ha.1 j).2])).mp hS1_zero k hk
      linarith
    funext k
    rw [he_val]
    by_cases h1 : k.val < t
    · rw [if_pos (Or.inl h1)]
      exact hpref k h1
    · by_cases h2 : M ≤ k.val ∧ k.val < M + t
      · rw [if_pos (Or.inr h2)]
        exact haS k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      · rw [if_neg (by tauto)]
        exact haR k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩)
  · right
    have hex : ∃ (j : ℕ) (hj : j < t), a ⟨j, by omega⟩ ≠ 1 := by
      by_contra hall
      apply hpref
      intro i hi
      by_contra hne'
      exact hall ⟨i.val, hi, hne'⟩
    let j := Nat.find hex
    rcases Nat.find_spec hex with ⟨hjt, hjne⟩
    let jf : Fin n := ⟨j, by omega⟩
    refine ⟨jf, ?_, ?_⟩
    · intro i hi
      have hilt : i.val < j := Fin.lt_def.mp hi
      have hai : a i = 1 := by
        by_contra hne'
        exact Nat.find_min hex hilt ⟨lt_trans hilt hjt, hne'⟩
      rw [hai, he_val, if_pos (Or.inl (lt_trans hilt hjt))]
    · rw [he_val, if_pos (Or.inl hjt)]
      exact lt_of_le_of_ne (ha.1 jf).2 hjne

/-- Universal discrete even-`m` unique lexicographic optimality: for every even `n ≥ 4` and every
even `m ∈ {2, ..., n - 2}`, `evenCandidate n m` is the unique lexicographically maximal feasible
subset. -/
theorem evenCandidate_unique_lexMax {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) :
    IsLexMax n m (evenCandidate n m) ∧
      ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n (evenCandidate n m) A →
        A = evenCandidate n m := by
  have hfeas := evenCandidate_isFeasible hn hne hm2 hmn hme
  have hmax : ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n A (evenCandidate n m) :=
    fun A hA => indLexLe_of_fracLexLe
      (evenCandidate_unique_frac_lexMax hn hne hm2 hmn hme (isFracFeasible_indVec hA))
  exact ⟨⟨hfeas, hmax⟩,
    fun A hA hle => indLexLe_antisymm hA.1 hfeas.1 (hmax A hA) hle⟩

/-! ## Section 3: Structure of `A*(n, m)`, odd prefix ceiling, boundary cases, and half-circle
barrier -/

/-- The unique optimal equilateral-triangle index `k*(6*q, 2*t + 3) < 2*q` across all three
density regimes:
- Regime I (`t < q`, i.e. `3 ≤ m ≤ n/3 + 1`): `k* = 0`;
- Regime II (`q ≤ t ≤ 2*q - 2`, i.e. `n/3 + 3 ≤ m ≤ 2*n/3 - 1`): `k* = t - q + 1`;
- Regime III (`2*q - 1 ≤ t ≤ 3*q - 3`, i.e. `2*n/3 + 1 ≤ m ≤ n - 3`): `k* = q - 1`. -/
def optTriangleIndex (q t : ℕ) : ℕ :=
  if t < q then 0
  else if t ≤ 2 * q - 2 then t - q + 1
  else q - 1

/-- Explicit closed form for `oddCandidate (6*q) (2*t + 3) (optTriangleIndex q t)`
in each of the three regimes. -/
theorem oddCandidate_opt_closed_form {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3) :
    let k := optTriangleIndex q t
    let T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
    let P : Finset ℕ :=
      if t < q then Finset.Ico 1 (t + 1)
      else if t ≤ 2 * q - 2 then (Finset.range (t + 1)).erase k
      else ((Finset.range (t + 2)).erase (q - 1)).erase (2 * q - 1)
    oddCandidate (6 * q) (2 * t + 3) k = T ∪ P ∪ P.image (fun i => i + 3 * q) := by
  intro k T P
  have hk_lt : k < 2 * q := by
    dsimp [k, optTriangleIndex]
    split_ifs <;> omega
  have hgen := (oddCandidate_eq_union_pairs (t := t) hq hk_lt).2 P
  apply hgen
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_range]
    dsimp [P, k, optTriangleIndex] at hx ⊢
    split_ifs at hx ⊢ <;>
      simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range] at hx <;> omega
  · dsimp [P, k, optTriangleIndex]
    split_ifs with h1 h2
    · rw [Nat.card_Ico]; omega
    · have hmem : t - q + 1 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.card_erase_of_mem hmem, Finset.card_range]; omega
    · have hmem1 : q - 1 ∈ Finset.range (t + 2) := Finset.mem_range.mpr (by omega)
      have hmem2 : 2 * q - 1 ∈ (Finset.range (t + 2)).erase (q - 1) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range]
      omega
  · intro x hx y hy hlt
    simp only [Finset.mem_erase, Finset.mem_range] at hy
    dsimp [P, k, optTriangleIndex] at hx hy ⊢
    split_ifs at hx hy ⊢ <;>
      simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range] at hx ⊢ <;> omega

/-- Exact leading-ones length of `A*(6*q, 2*t + 3)`: it contains `Finset.range L` and omits `L`,
where `L = min (t + 1) (2 * q - 1)`. -/
theorem oddCandidate_opt_leading_ones {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3) :
    let A := oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)
    let L := min (t + 1) (2 * q - 1)
    Finset.range L ⊆ A ∧ L ∉ A := by
  intro A L
  have hcf := oddCandidate_opt_closed_form hq ht
  change A = _ at hcf
  rw [hcf]
  dsimp [L, optTriangleIndex]
  split_ifs with h1 h2
  · have hmin : min (t + 1) (2 * q - 1) = t + 1 := by omega
    rw [hmin]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hlt := Finset.mem_range.mp hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
        Finset.mem_image]
      by_cases hx0 : x = 0
      · left; left; left; exact hx0
      · left; right; omega
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
        Finset.mem_image]
      rintro (((h | h | h) | h) | ⟨i, hi, hi'⟩) <;> omega
  · have hmin : min (t + 1) (2 * q - 1) = t + 1 := by omega
    rw [hmin]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hlt := Finset.mem_range.mp hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_range, Finset.mem_image]
      by_cases hxk : x = t - q + 1
      · left; left; left; exact hxk
      · left; right; exact ⟨hxk, hlt⟩
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_range, Finset.mem_image]
      rintro (((h | h | h) | h) | ⟨i, hi, hi'⟩) <;> omega
  · have hmin : min (t + 1) (2 * q - 1) = 2 * q - 1 := by omega
    rw [hmin]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hlt := Finset.mem_range.mp hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_range, Finset.mem_image]
      by_cases hxk : x = q - 1
      · left; left; left; exact hxk
      · left; right; exact ⟨by omega, hxk, by omega⟩
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_range, Finset.mem_image]
      rintro (((h | h | h) | h) | ⟨i, hi, hi'⟩) <;> omega

/-- `optTriangleIndex q t` is the unique strict lexicographic maximizer of
`oddCandidate (6 * q) (2 * t + 3) k` over `0 ≤ k < 2 * q`. -/
theorem oddCandidate_unique_best_k {q t k : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3)
    (hk : k < 2 * q) (hne : k ≠ optTriangleIndex q t) :
    IndLexLt (6 * q) (oddCandidate (6 * q) (2 * t + 3) k)
      (oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)) := by
  set k₀ := optTriangleIndex q t
  set A₀ := oddCandidate (6 * q) (2 * t + 3) k₀
  set Ak := oddCandidate (6 * q) (2 * t + 3) k
  have hlead := oddCandidate_opt_leading_ones hq ht
  change Finset.range (min (t + 1) (2 * q - 1)) ⊆ A₀ ∧ _ at hlead
  set b₁ : ℕ := if k < q then k + q else k - q
  set b₂ : ℕ := if k < q then k + 2 * q else k + q
  set free : Finset ℕ := ((Finset.range (3 * q)).erase k).erase b₁ |>.erase b₂
  have hb₁_not : b₁ ∉ Ak := by
    set T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
    have hnot : b₁ ∉ T := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, b₁]
      split_ifs <;> omega
    have hblk : b₁ + 3 * q ∈ T := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, b₁]
      split_ifs with h
      · right; right; omega
      · right; left; omega
    have heq : Ak =
        ((List.range (3 * q)).foldl (greedyPairStep (2 * (3 * q))) (T, t)).1 := by
      dsimp [Ak, oddCandidate]
      have hd1 : 6 * q / 2 = 3 * q := by omega
      have hd2 : 6 * q / 3 = 2 * q := by omega
      have hd3 : 2 * (2 * q) = 4 * q := by ring
      have hd4 : (2 * t + 3 - 3) / 2 = t := by omega
      have hd5 : 6 * q = 2 * (3 * q) := by ring
      rw [hd1, hd2, hd3, hd4, hd5]
    rw [heq]
    exact foldl_greedyPairStep_notMem (M := 3 * q) (by dsimp [b₁]; split_ifs <;> omega)
      (List.range (3 * q)) T t (fun i hi => List.mem_range.mp hi) hnot (Or.inl hblk)
  by_cases hkq : q ≤ k
  · have hb₁_eq : b₁ = k - q := if_neg (by omega)
    by_cases hlt : k - q < min (t + 1) (2 * q - 1)
    · refine indLexLt_of_range_subset (j := b₁) (by omega) hb₁_not ?_
      exact (Finset.range_mono (by omega)).trans hlead.1
    · have ht_lt : t < q := by omega
      have hP : Ak = {k, k + 2 * q, k + 4 * q} ∪
          Finset.range t ∪ (Finset.range t).image (fun i => i + 3 * q) := by
        apply (oddCandidate_eq_union_pairs hq hk).2 (Finset.range t)
        · intro x hx
          have h := Finset.mem_range.mp hx
          simp only [Finset.mem_erase, Finset.mem_range]
          split_ifs <;> omega
        · exact Finset.card_range t
        · intro x hx y _ hyx
          exact Finset.mem_range.mpr (lt_trans hyx (Finset.mem_range.mp hx))
      have ht_not : t ∉ Ak := by
        rw [hP]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range,
          Finset.mem_image]
        rintro (((h | h | h) | h) | ⟨i, hi, hi'⟩) <;> omega
      refine indLexLt_of_range_subset (j := t) (by omega) ht_not ?_
      exact (Finset.range_mono (by omega)).trans hlead.1
  · have hk_lt_q : k < q := by omega
    have hb₁_eq : b₁ = k + q := if_pos hk_lt_q
    by_cases h1 : t < q
    · have hk0 : k₀ = 0 := by simp [k₀, optTriangleIndex, h1]
      have hkpos : 0 < k := by omega
      by_cases htk : t < k
      · have hP : Ak = {k, k + 2 * q, k + 4 * q} ∪
            Finset.range t ∪ (Finset.range t).image (fun i => i + 3 * q) := by
          apply (oddCandidate_eq_union_pairs hq hk).2 (Finset.range t)
          · intro x hx
            have h := Finset.mem_range.mp hx
            simp only [Finset.mem_erase, Finset.mem_range, if_pos hk_lt_q]
            omega
          · exact Finset.card_range t
          · intro x hx y _ hyx
            exact Finset.mem_range.mpr (lt_trans hyx (Finset.mem_range.mp hx))
        have ht_not : t ∉ Ak := by
          rw [hP]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range,
            Finset.mem_image]
          rintro (((h | h | h) | h) | ⟨i, hi, hi'⟩) <;> omega
        exact indLexLt_of_range_subset (j := t) (by omega) ht_not
          ((Finset.range_mono (by omega)).trans hlead.1)
      · have hP : Ak = {k, k + 2 * q, k + 4 * q} ∪
            (Finset.range (t + 1)).erase k ∪
            ((Finset.range (t + 1)).erase k).image (fun i => i + 3 * q) := by
          apply (oddCandidate_eq_union_pairs hq hk).2 ((Finset.range (t + 1)).erase k)
          · intro x hx
            simp only [Finset.mem_erase, Finset.mem_range] at hx
            simp only [Finset.mem_erase, Finset.mem_range, if_pos hk_lt_q]
            omega
          · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
            omega
          · intro x hx y hy hyx
            simp only [Finset.mem_erase, Finset.mem_range] at hx hy ⊢
            exact ⟨hy.2.2.1, lt_trans hyx hx.2⟩
        have hcf := oddCandidate_opt_closed_form hq ht
        change A₀ = _ at hcf
        refine ⟨2 * q, by omega, ?_, ?_, ?_⟩
        · intro i hi
          rw [hP, hcf]
          simp only [optTriangleIndex, if_pos h1, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico,
            Finset.mem_image]
          constructor
          · rintro (((rfl | rfl | rfl) | ⟨hik, hit⟩) | ⟨a, _, rfl⟩)
            · left; right; omega
            · omega
            · omega
            · by_cases hi0 : i = 0
              · left; left; left; exact hi0
              · left; right; omega
            · omega
          · rintro (((rfl | rfl | rfl) | ⟨hi1, hit⟩) | ⟨a, _, rfl⟩)
            · left; right; omega
            · omega
            · omega
            · by_cases hik : i = k
              · left; left; left; exact hik
              · left; right; exact ⟨hik, hit⟩
            · omega
        · rw [hP]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
            Finset.mem_range, Finset.mem_image]
          rintro (((h | h | h) | ⟨_, h⟩) | ⟨a, _, h⟩) <;> omega
        · rw [hcf]
          simp [optTriangleIndex, if_pos h1]
    · by_cases h2 : t ≤ 2 * q - 2
      · have hk0 : k₀ = t - q + 1 := by simp [k₀, optTriangleIndex, h1, h2]
        by_cases hlt : k < k₀
        · refine indLexLt_of_range_subset (j := b₁) (by omega) hb₁_not ?_
          exact (Finset.range_mono (by omega)).trans hlead.1
        · have hgt : k₀ < k := by omega
          have hP : Ak = {k, k + 2 * q, k + 4 * q} ∪
              (Finset.range (t + 1)).erase k ∪
              ((Finset.range (t + 1)).erase k).image (fun i => i + 3 * q) := by
            apply (oddCandidate_eq_union_pairs hq hk).2 ((Finset.range (t + 1)).erase k)
            · intro x hx
              simp only [Finset.mem_erase, Finset.mem_range] at hx
              simp only [Finset.mem_erase, Finset.mem_range, if_pos hk_lt_q]
              omega
            · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
              omega
            · intro x hx y hy hyx
              simp only [Finset.mem_erase, Finset.mem_range] at hx hy ⊢
              exact ⟨hy.2.2.1, lt_trans hyx hx.2⟩
          have hcf := oddCandidate_opt_closed_form hq ht
          change A₀ = _ at hcf
          refine ⟨k₀ + 2 * q, by omega, ?_, ?_, ?_⟩
          · intro i hi
            rw [hP, hcf]
            simp only [optTriangleIndex, if_neg h1, if_pos h2, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_range,
              Finset.mem_image]
            constructor
            · rintro (((rfl | rfl | rfl) | ⟨_, hit⟩) | ⟨a, _, rfl⟩)
              · left; right; exact ⟨by omega, by omega⟩
              · omega
              · omega
              · by_cases hik0 : i = t - q + 1
                · left; left; left; exact hik0
                · left; right; exact ⟨hik0, hit⟩
              · omega
            · rintro (((rfl | rfl | rfl) | ⟨_, hit⟩) | ⟨a, _, rfl⟩)
              · left; right; exact ⟨by omega, by omega⟩
              · omega
              · omega
              · by_cases hik : i = k
                · left; left; left; exact hik
                · left; right; exact ⟨hik, hit⟩
              · omega
          · rw [hP]
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase, Finset.mem_range, Finset.mem_image]
            rintro (((h | h | h) | ⟨_, h⟩) | ⟨a, _, h⟩) <;> omega
          · rw [hcf, hk0]
            simp [optTriangleIndex, if_neg h1, if_pos h2]
      · have hk0 : k₀ = q - 1 := by simp [k₀, optTriangleIndex, h1, h2]
        have hlt : k < q - 1 := by omega
        refine indLexLt_of_range_subset (j := b₁) (by omega) hb₁_not ?_
        exact (Finset.range_mono (by omega)).trans hlead.1

/-- Complete resolution (disproof) of MathOverflow question 504554, matching the exact conjectured
optimality assertion across all `6 ∣ n` and `m ∈ {2, ..., n - 2}`. -/
theorem mathoverflow_504554 :
    ¬ (∀ n : ℕ, 0 < n → 6 ∣ n →
        ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
          (Even m →
            ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n A (evenCandidate n m)) ∧
          (Odd m →
            ∀ k : ℕ, k < n / 3 →
              (∀ k' : ℕ, k' < n / 3 → IndLexLe n (oddCandidate n m k') (oddCandidate n m k)) →
              ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n A (oddCandidate n m k))) := by
  intro hconj
  have hodd := (hconj 210 (by norm_num) ⟨35, by norm_num⟩ 187 (by norm_num) (by norm_num)).2
    ⟨93, by ring⟩
  set k₀ : ℕ := optTriangleIndex 35 92
  have hk₀_lt : k₀ < 210 / 3 := by
    simp [k₀, optTriangleIndex]
  have hk₀_max : ∀ k' < 210 / 3,
      IndLexLe 210 (oddCandidate 210 187 k') (oddCandidate 210 187 k₀) := by
    intro k' hk'
    by_cases heq : k' = k₀
    · subst heq
      exact Or.inl (fun _ _ => Iff.rfl)
    · right
      have h := oddCandidate_unique_best_k (q := 35) (t := 92) (k := k')
        (by norm_num) (by norm_num) (by omega) heq
      exact h
  have hle := hodd k₀ hk₀_lt hk₀_max counterexample210 counterexample210_isFeasible
  have hlt := counterexample210_strictly_beats_all (k := k₀) (by omega)
  exact ((indLexLe_not_iff_indLexLt 210 counterexample210 (oddCandidate 210 187 k₀)).mpr hlt) hle

/-- Universal continuous odd prefix ceiling: for every even `n ≥ 6` and every `t ≤ n / 2 - 3`
(odd weight `m = 2 * t + 3 ∈ {3, ..., n - 3}`), no continuous feasible vector
`a : Fin n → ℝ` satisfies `a_i = 1` for all `0 ≤ i < t + 2`. -/
theorem odd_frac_prefix_ceiling {n t : ℕ} (hn : 6 ≤ n) (hne : Even n) (ht : t ≤ n / 2 - 3)
    {a : Fin n → ℝ} (ha : IsFracFeasible n ((2 * t + 3 : ℕ) : ℝ) a) :
    ¬ (∀ i : Fin n, i.val < t + 2 → a i = 1) := by
  intro hpref
  rcases hne with ⟨M, hM_eq⟩
  have hn2 : n = 2 * M := by omega
  have hM : 3 ≤ M := by omega
  have htM : t + 3 ≤ M := by omega
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnr : (0 : ℝ) < (n : ℝ) := by positivity
  have hnMr : (n : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hn2
  have htMr : (t : ℝ) + 3 ≤ (M : ℝ) := by exact_mod_cast htM
  set θ : ℝ := Real.pi * ((t : ℝ) + 1) / (n : ℝ)
  set v : Fin n → ℝ := fun k => Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ) - θ)
  set c : ℝ := -Real.cos θ
  have hrot : ∑ k : Fin n, a k * v k = 0 := rotated_cos_sum_eq_zero (by omega) ha.2.2 θ
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (mul_nonneg (le_of_lt hpi) (by positivity)) (le_of_lt hnr)
  have hθ2 : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [div_lt_div_iff₀ hnr (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  set P : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < t + 2)
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => M + 1 ≤ k.val ∧ k.val < M + t + 2)
  set R : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => t + 2 ≤ k.val ∧ ¬ (M + 1 ≤ k.val ∧ k.val < M + t + 2))
  have hPS : Disjoint P S := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [P, S, Finset.mem_filter] at h1 h2; omega
  have hPR : Disjoint P R := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [P, R, Finset.mem_filter] at h1 h2; omega
  have hSR : Disjoint S R := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [S, R, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2
  have huniv : (Finset.univ : Finset (Fin n)) = P ∪ (S ∪ R) := by
    ext k
    simp only [P, S, R, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : k.val < t + 2
    · exact Or.inl h1
    · right
      by_cases h2 : M + 1 ≤ k.val ∧ k.val < M + t + 2
      · exact Or.inl h2
      · exact Or.inr ⟨by omega, h2⟩
  have hPcard : P.card = t + 2 := by
    refine Eq.trans ?_ (Finset.card_range (t + 2))
    refine Finset.card_bij (fun k _ => k.val)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hScard : S.card = t + 1 := by
    refine Eq.trans ?_ (Finset.card_range (t + 1))
    refine Finset.card_bij (fun k _ => k.val - (M + 1)) ?_ ?_ ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      exact Fin.ext (by omega)
    · intro i hi
      have h : i < t + 1 := Finset.mem_range.mp hi
      exact ⟨⟨M + 1 + i, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩
  have hPS_v : ∑ k ∈ P, v k + ∑ k ∈ S, v k = Real.cos θ := by
    let k0 : Fin n := ⟨0, by omega⟩
    have hk0 : k0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < t + 2 by omega⟩
    rw [← Finset.add_sum_erase P v hk0]
    have hvk0 : v k0 = Real.cos θ := by
      simp [v, k0, Real.cos_neg]
    have hcancel : ∑ k ∈ S, v k = ∑ k ∈ P.erase k0, -v k := by
      refine Finset.sum_bij (fun k _ => ⟨k.val - M, by have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        have h : M + 1 ≤ k.val ∧ k.val < M + t + 2 := (Finset.mem_filter.mp hk).2
        refine Finset.mem_erase.mpr ⟨?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [k0] at hv
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val h
        exact Fin.ext (by dsimp at hv; omega)
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hj0, hjP⟩
        have h : j.val < t + 2 := (Finset.mem_filter.mp hjP).2
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hz => hj0 (Fin.ext hz))
        exact ⟨⟨j.val + M, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show M + 1 ≤ j.val + M ∧ j.val + M < M + t + 2 by omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro k hk
        have h := (Finset.mem_filter.mp hk).2
        dsimp [v]
        have hkr : (k.val : ℝ) = ((k.val - M : ℕ) : ℝ) + (M : ℝ) := by
          exact_mod_cast (show k.val = k.val - M + M by omega)
        have harg : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) - θ =
            (2 * Real.pi * ((k.val - M : ℕ) : ℝ) / (n : ℝ) - θ) + Real.pi := by
          rw [hkr, hnMr]
          field_simp
          ring
        rw [harg, Real.cos_add_pi]
    rw [hvk0, hcancel, Finset.sum_neg_distrib]
    ring
  have hvS : ∀ k ∈ S, v k ≤ c := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    have hklo : (M : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (show M ≤ k.val by omega)
    have hkhi : (k.val : ℝ) ≤ (M : ℝ) + (t : ℝ) + 1 := by
      have : k.val ≤ M + t + 1 := by omega
      exact_mod_cast this
    apply cos_le_neg_cos_of_between (by linarith)
    · dsimp [θ]
      have h1 : Real.pi - Real.pi * ((t : ℝ) + 1) / (n : ℝ) =
          (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) + 1)) / (n : ℝ) := by
        rw [hnMr]; field_simp
      rw [h1, ← sub_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hnr)
    · dsimp [θ]
      have h1 : Real.pi + Real.pi * ((t : ℝ) + 1) / (n : ℝ) =
          (2 * Real.pi * ((M : ℝ) + (t : ℝ) + 1) - Real.pi * ((t : ℝ) + 1)) / (n : ℝ) := by
        rw [hnMr]; field_simp; ring
      rw [h1, ← sub_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hnr)
  have hvR : ∀ k ∈ R, c ≤ v k := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    by_cases hkM : k.val = M
    · dsimp [v, c, θ]
      have heq_cos : Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
          Real.pi * ((t : ℝ) + 1) / (n : ℝ)) =
          -Real.cos (Real.pi * ((t : ℝ) + 1) / (n : ℝ)) := by
        rw [hkM, ← Real.cos_pi_sub]
        congr 1
        rw [hnMr]; field_simp
      exact le_of_eq heq_cos.symm
    · apply le_of_lt
      by_cases hlt : k.val < M
      · have hklo : (t : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast h.1
        have hkhi : (k.val : ℝ) < (M : ℝ) := by exact_mod_cast hlt
        apply cos_gt_neg_cos_of_abs hθ0
        · dsimp [θ]
          have h1 : -(Real.pi - Real.pi * ((t : ℝ) + 1) / (n : ℝ)) =
              (Real.pi * ((t : ℝ) + 1) - 2 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          rw [h1, ← sub_div, div_lt_div_iff_of_pos_right hnr]
          nlinarith
        · dsimp [θ]
          have h1 : Real.pi - Real.pi * ((t : ℝ) + 1) / (n : ℝ) =
              (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) + 1)) / (n : ℝ) := by
            rw [hnMr]; field_simp
          rw [h1, ← sub_div, div_lt_div_iff_of_pos_right hnr]
          nlinarith
      · have hklo : M + t + 2 ≤ k.val := by omega
        have hklor : (M : ℝ) + (t : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hklo
        have hkhir : (k.val : ℝ) < 2 * (M : ℝ) := by
          exact_mod_cast (show k.val < 2 * M by omega)
        have hshift : v k = Real.cos
            (2 * Real.pi * (k.val : ℝ) / (n : ℝ) - θ - 2 * Real.pi) := by
          dsimp [v]; rw [Real.cos_sub_two_pi]
        rw [hshift]
        apply cos_gt_neg_cos_of_abs hθ0
        · dsimp [θ]
          have h1 : -(Real.pi - Real.pi * ((t : ℝ) + 1) / (n : ℝ)) =
              (Real.pi * ((t : ℝ) + 1) - 2 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          have h2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) + 1) / (n : ℝ) - 2 * Real.pi =
              (2 * Real.pi * (k.val : ℝ) - Real.pi * ((t : ℝ) + 1) -
                4 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          rw [h1, h2, div_lt_div_iff_of_pos_right hnr]
          nlinarith
        · dsimp [θ]
          have h1 : Real.pi - Real.pi * ((t : ℝ) + 1) / (n : ℝ) =
              (2 * Real.pi * (M : ℝ) - Real.pi * ((t : ℝ) + 1)) / (n : ℝ) := by
            rw [hnMr]; field_simp
          have h2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) -
              Real.pi * ((t : ℝ) + 1) / (n : ℝ) - 2 * Real.pi =
              (2 * Real.pi * (k.val : ℝ) - Real.pi * ((t : ℝ) + 1) -
                4 * Real.pi * (M : ℝ)) / (n : ℝ) := by
            rw [hnMr]; field_simp; ring
          rw [h1, h2, div_lt_div_iff_of_pos_right hnr]
          nlinarith
  have hPa : ∑ k ∈ P, a k = (t : ℝ) + 2 := by
    calc ∑ k ∈ P, a k = ∑ _k ∈ P, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk => hpref k (Finset.mem_filter.mp hk).2
      _ = (t : ℝ) + 2 := by simp [hPcard]
  have hPav : ∑ k ∈ P, a k * v k = ∑ k ∈ P, v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hpref k (Finset.mem_filter.mp hk).2, one_mul]
  have hSR_sum : ∑ k ∈ S, (1 - a k) = ∑ k ∈ R, a k := by
    have htot := ha.2.1
    rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hPS, hPR⟩),
      Finset.sum_union hSR, hPa] at htot
    push_cast at htot
    rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
    push_cast
    linarith
  have hS_nn : 0 ≤ ∑ k ∈ S, (1 - a k) * (c - v k) :=
    Finset.sum_nonneg fun k hk =>
      mul_nonneg (by linarith [(ha.1 k).2]) (by linarith [hvS k hk])
  have hR_nn : 0 ≤ ∑ k ∈ R, a k * (v k - c) :=
    Finset.sum_nonneg fun k hk =>
      mul_nonneg (ha.1 k).1 (by linarith [hvR k hk])
  rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hPS, hPR⟩),
    Finset.sum_union hSR, hPav] at hrot
  have h1 : ∑ k ∈ S, (1 - a k) * (c - v k) =
      c * ∑ k ∈ S, (1 - a k) - ∑ k ∈ S, v k + ∑ k ∈ S, a k * v k := by
    have : ∀ k ∈ S, (1 - a k) * (c - v k) = c * (1 - a k) - v k + a k * v k :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have h2 : ∑ k ∈ R, a k * (v k - c) = ∑ k ∈ R, a k * v k - c * ∑ k ∈ R, a k := by
    have : ∀ k ∈ R, a k * (v k - c) = a k * v k - c * a k := fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, hSR_sum] at hS_nn
  rw [h2] at hR_nn
  linarith

/-- For every `q ≥ 1` and every `t ≤ 2 * q - 2` (with `t ≤ 3 * q - 3`, i.e. all odd
`3 ≤ m ≤ 2 * n / 3 - 1`), `A*(6*q, 2*t + 3)` attains the exact maximum leading-ones prefix length
`t + 1 = (m - 1) / 2` among all feasible subsets. -/
theorem odd_prefix_exact_le_two_thirds {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3)
    (ht2 : t ≤ 2 * q - 2) :
    Finset.range (t + 1) ⊆
        oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t) ∧
      ∀ A : Finset ℕ, IsFeasible (6 * q) (2 * t + 3) A → ¬ (Finset.range (t + 2) ⊆ A) := by
  have hlead := oddCandidate_opt_leading_ones hq ht
  have hmin : min (t + 1) (2 * q - 1) = t + 1 := by omega
  refine ⟨by simpa [hmin] using hlead.1, ?_⟩
  intro A hA hsub
  refine odd_frac_prefix_ceiling (n := 6 * q) (t := t) (by omega) ⟨3 * q, by ring⟩ (by omega)
    (isFracFeasible_indVec hA) ?_
  intro i hi
  simp [indVec, hsub (Finset.mem_range.mpr hi)]

private lemma three_term_vanishing_eq_triangle {n : ℕ} (hn : 3 ≤ n) {A : Finset ℕ}
    (hsub : A ⊆ Finset.range n) (hcard : A.card = 3) (hsum : ∑ k ∈ A, zeta n k = 0) :
    3 ∣ n ∧ ∃ r < n / 3, A = {r, r + n / 3, r + 2 * (n / 3)} := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  set r := A.min' hne
  have hr_mem : r ∈ A := Finset.min'_mem A hne
  have hr_lt : r < n := Finset.mem_range.mp (hsub hr_mem)
  have hcard2 : (A.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr_mem, hcard]
  rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv_ne, huv_eq⟩
  wlog huv : u < v generalizing u v
  · exact this v u huv_ne.symm (by rw [Finset.pair_comm, huv_eq]) (by omega)
  have huA : u ∈ A := Finset.mem_of_mem_erase (huv_eq ▸ Finset.mem_insert_self u {v})
  have hvA : v ∈ A := Finset.mem_of_mem_erase
    (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hru : r < u := lt_of_le_of_ne (Finset.min'_le A u huA) fun h => by
    have hmem : u ∈ A.erase r := huv_eq.symm ▸ Finset.mem_insert_self u {v}
    exact (Finset.mem_erase.mp hmem).1 h.symm
  have hvn : v < n := Finset.mem_range.mp (hsub hvA)
  have hA_eq : A = {r, u, v} := by
    rw [← Finset.insert_erase hr_mem, huv_eq]
  set a := u - r
  set b := v - r
  have hsum3 : 1 + zeta n a + zeta n b = 0 := by
    have h1 : zeta n r * (1 + zeta n a + zeta n b) = 0 := by
      rw [mul_add, mul_add, mul_one, ← zeta_add, ← zeta_add,
        show r + a = u by omega, show r + b = v by omega]
      rw [hA_eq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, ← add_assoc] at hsum
      exact hsum
    have hzr : zeta n r ≠ 0 := Complex.exp_ne_zero _
    exact (mul_eq_zero.mp h1).resolve_left hzr
  set θa : ℝ := 2 * Real.pi * (a : ℝ) / (n : ℝ)
  set θb : ℝ := 2 * Real.pi * (b : ℝ) / (n : ℝ)
  have hza : zeta n a = Complex.exp ((θa : ℂ) * Complex.I) := by
    unfold zeta; dsimp [θa]; congr 1; push_cast; ring
  have hzb : zeta n b = Complex.exp ((θb : ℂ) * Complex.I) := by
    unfold zeta; dsimp [θb]; congr 1; push_cast; ring
  have hcos_sum : Real.cos θa + Real.cos θb = -1 := by
    have h := congrArg Complex.re hsum3
    rw [hza, hzb] at h
    simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.zero_re] at h
    linarith
  have hsin_sum : Real.sin θa + Real.sin θb = 0 := by
    have h := congrArg Complex.im hsum3
    rw [hza, hzb] at h
    simp only [Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
      Complex.zero_im] at h
    linarith
  have hca : Real.cos θa = -(1 / 2) := by
    have h1 : (Real.cos θb) ^ 2 + (Real.sin θb) ^ 2 = 1 := Real.cos_sq_add_sin_sq θb
    have h2 : (Real.cos θa) ^ 2 + (Real.sin θa) ^ 2 = 1 := Real.cos_sq_add_sin_sq θa
    have hcb : Real.cos θb = -1 - Real.cos θa := by linarith
    have hsb : Real.sin θb = -Real.sin θa := by linarith
    rw [hcb, hsb] at h1
    linarith
  have hcb : Real.cos θb = -(1 / 2) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnr : (0 : ℝ) < (n : ℝ) := by positivity
  have hθa_bounds : 0 < θa ∧ θa < 2 * Real.pi := by
    dsimp [θa]
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have han : (a : ℝ) < (n : ℝ) := by exact_mod_cast (show a < n by omega)
    exact ⟨by positivity, (div_lt_iff₀ hnr).mpr (by nlinarith)⟩
  have hθb_bounds : θa < θb ∧ θb < 2 * Real.pi := by
    dsimp [θa, θb]
    have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast (show a < b by omega)
    have hbn : (b : ℝ) < (n : ℝ) := by exact_mod_cast (show b < n by omega)
    exact ⟨div_lt_div_of_pos_right (by nlinarith) hnr, (div_lt_iff₀ hnr).mpr (by nlinarith)⟩
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos_43 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
  have hroot : ∀ φ : ℝ, 0 < φ → φ < 2 * Real.pi → Real.cos φ = -(1 / 2) →
      φ = 2 * Real.pi / 3 ∨ φ = 4 * Real.pi / 3 := by
    intro φ h0 h2 hφ
    by_cases hle : φ ≤ Real.pi
    · left
      rcases lt_trichotomy φ (2 * Real.pi / 3) with hlt | heq | hgt
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt h0) (by linarith) hlt
        linarith
      · exact heq
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hle hgt
        linarith
    · right
      have heq_c : Real.cos (2 * Real.pi - φ) = -(1 / 2) := by
        rw [← Real.cos_neg (2 * Real.pi - φ),
          show -(2 * Real.pi - φ) = φ - 2 * Real.pi by ring, Real.cos_sub_two_pi, hφ]
      rcases lt_trichotomy (2 * Real.pi - φ) (2 * Real.pi / 3) with hlt | heq | hgt
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hlt
        linarith
      · linarith
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hgt
        linarith
  have ha_val : θa = 2 * Real.pi / 3 := by
    rcases hroot θa hθa_bounds.1 hθa_bounds.2 hca with h | h
    · exact h
    · rcases hroot θb (lt_trans hθa_bounds.1 hθb_bounds.1) hθb_bounds.2 hcb with hb | hb <;>
        linarith
  have hb_val : θb = 4 * Real.pi / 3 := by
    rcases hroot θb (lt_trans hθa_bounds.1 hθb_bounds.1) hθb_bounds.2 hcb with hb | hb
    · linarith
    · exact hb
  have h3a : 3 * a = n := by
    dsimp [θa] at ha_val
    have h1 : 3 * (a : ℝ) = (n : ℝ) := by
      have h2 : 2 * Real.pi * (a : ℝ) * 3 = 2 * Real.pi * (n : ℝ) := by
        have := (div_eq_div_iff (ne_of_gt hnr) (by norm_num : (3 : ℝ) ≠ 0)).mp ha_val
        linarith
      nlinarith
    exact_mod_cast h1
  have h3b : 3 * b = 2 * n := by
    dsimp [θb] at hb_val
    have h1 : 3 * (b : ℝ) = 2 * (n : ℝ) := by
      have h2 : 2 * Real.pi * (b : ℝ) * 3 = 4 * Real.pi * (n : ℝ) := by
        have := (div_eq_div_iff (ne_of_gt hnr) (by norm_num : (3 : ℝ) ≠ 0)).mp hb_val
        linarith
      nlinarith
    exact_mod_cast h1
  refine ⟨⟨a, by omega⟩, r, by omega, ?_⟩
  rw [hA_eq]
  have hu_eq : u = r + n / 3 := by omega
  have hv_eq : v = r + 2 * (n / 3) := by omega
  rw [hu_eq, hv_eq]

/-- Universal unique lexicographic optimality at `m = 3`: for every positive `n` divisible by `6`,
`oddCandidate n 3 0 = {0, n/3, 2*(n/3)}` is the unique lexicographically maximal feasible subset
of cardinality `3`. -/
theorem oddCandidate_unique_lexMax_three {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    IsLexMax n 3 (oddCandidate n 3 0) ∧
      ∀ A : Finset ℕ, IsFeasible n 3 A → IndLexLe n (oddCandidate n 3 0) A →
        A = oddCandidate n 3 0 := by
  rcases h6 with ⟨q, rfl⟩
  have hq : 0 < q := by omega
  have hfeas := oddCandidate_isFeasible (n := 6 * q) (m := 3) (k := 0) (by omega) ⟨q, rfl⟩
    (by omega) (by omega) ⟨1, by ring⟩ (by omega)
  have h0_eq : oddCandidate (6 * q) 3 0 = {0, 2 * q, 4 * q} := by
    have hcf := oddCandidate_opt_closed_form (q := q) (t := 0) hq (by omega)
    simpa [optTriangleIndex, hq] using hcf
  have hmax : ∀ A : Finset ℕ, IsFeasible (6 * q) 3 A →
      IndLexLe (6 * q) A (oddCandidate (6 * q) 3 0) := by
    intro A hA
    rcases three_term_vanishing_eq_triangle (by omega) hA.1 hA.2.1 hA.2.2 with ⟨-, r, hr, hAr⟩
    have hd : 6 * q / 3 = 2 * q := by omega
    have hd2 : 2 * (2 * q) = 4 * q := by ring
    rw [hd, hd2] at hAr
    by_cases hr0 : r = 0
    · subst hr0
      rw [h0_eq, hAr, zero_add, zero_add]
      exact Or.inl (fun _ _ => Iff.rfl)
    · right
      refine ⟨0, by omega, fun i hi => by omega, ?_, ?_⟩
      · rw [hAr]; simp; omega
      · rw [h0_eq]; simp
  exact ⟨⟨hfeas, hmax⟩, fun A hA hle => indLexLe_antisymm hA.1 hfeas.1 (hmax A hA) hle⟩

/-- Universal unique lexicographic optimality at `m = n - 3`: for every `n ≥ 12` divisible by `6`,
`oddCandidate n (n - 3) (n / 6 - 1)` is the unique lexicographically maximal feasible subset of
cardinality `n - 3`. -/
theorem oddCandidate_unique_lexMax_sub_three {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    IsLexMax n (n - 3) (oddCandidate n (n - 3) (n / 6 - 1)) ∧
      ∀ A : Finset ℕ, IsFeasible n (n - 3) A →
        IndLexLe n (oddCandidate n (n - 3) (n / 6 - 1)) A →
        A = oddCandidate n (n - 3) (n / 6 - 1) := by
  rcases h6 with ⟨q, rfl⟩
  have hq : 2 ≤ q := by omega
  have hd6 : 6 * q / 6 - 1 = q - 1 := by omega
  rw [hd6]
  have hm_eq : 6 * q - 3 = 2 * (3 * q - 3) + 3 := by omega
  have hfeas := oddCandidate_isFeasible (n := 6 * q) (m := 6 * q - 3) (k := q - 1) (by omega)
    ⟨q, rfl⟩ (by omega) (by omega) ⟨3 * q - 2, by omega⟩ (by omega)
  have hopt_idx : optTriangleIndex q (3 * q - 3) = q - 1 := by
    simp only [optTriangleIndex]
    split_ifs <;> omega
  have hopt_eq : oddCandidate (6 * q) (6 * q - 3) (q - 1) =
      Finset.range (6 * q) \ {2 * q - 1, 4 * q - 1, 6 * q - 1} := by
    have hcf := oddCandidate_opt_closed_form (q := q) (t := 3 * q - 3) (by omega) le_rfl
    rw [hm_eq, ← hopt_idx, hcf, hopt_idx]
    have h1 : ¬ (3 * q - 3 < q) := by omega
    have h2 : ¬ (3 * q - 3 ≤ 2 * q - 2) := by omega
    simp only [if_neg h1, if_neg h2]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_range, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro (((rfl | h | h) | ⟨hx1, hx2, hx3⟩) | ⟨a, ⟨ha1, ha2, ha3⟩, rfl⟩) <;> omega
    · rintro ⟨hx, hnot⟩
      by_cases hxq : x = q - 1
      · left; left; left; exact hxq
      · by_cases hx3 : x = q - 1 + 2 * q
        · left; left; right; left; exact hx3
        · by_cases hx5 : x = q - 1 + 4 * q
          · left; left; right; right; exact hx5
          · by_cases hlo : x < 3 * q - 1
            · left; right; omega
            · right; exact ⟨x - 3 * q, ⟨by omega, by omega, by omega⟩, by omega⟩
  have hmax : ∀ A : Finset ℕ, IsFeasible (6 * q) (6 * q - 3) A →
      IndLexLe (6 * q) A (oddCandidate (6 * q) (6 * q - 3) (q - 1)) := by
    intro A hA
    set B := Finset.range (6 * q) \ A
    have hBsub : B ⊆ Finset.range (6 * q) := Finset.sdiff_subset
    have hBcard : B.card = 3 := by
      rw [Finset.card_sdiff_of_subset hA.1, Finset.card_range, hA.2.1]
      omega
    have hBsum : ∑ k ∈ B, zeta (6 * q) k = 0 :=
      sum_sdiff_zeta_eq_zero (by omega) hA.1 hA.2.2
    rcases three_term_vanishing_eq_triangle (by omega) hBsub hBcard hBsum with ⟨-, r, hr, hBr⟩
    have hd3 : 6 * q / 3 = 2 * q := by omega
    have hd4 : 2 * (2 * q) = 4 * q := by ring
    rw [hd3, hd4] at hBr
    have hA_eq : A = Finset.range (6 * q) \ {r, r + 2 * q, r + 4 * q} := by
      rw [← hBr, Finset.sdiff_sdiff_eq_self hA.1]
    by_cases hrmax : r = 2 * q - 1
    · subst hrmax
      rw [hopt_eq, hA_eq]
      have h1 : 2 * q - 1 + 2 * q = 4 * q - 1 := by omega
      have h2 : 2 * q - 1 + 4 * q = 6 * q - 1 := by omega
      rw [h1, h2]
      exact Or.inl (fun _ _ => Iff.rfl)
    · right
      have hrlt : r < 2 * q - 1 := by omega
      refine ⟨r, by omega, ?_, ?_, ?_⟩
      · intro i hi
        rw [hA_eq, hopt_eq]
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (intro _; refine ⟨by omega, ?_⟩; omega)
      · rw [hA_eq]; simp
      · rw [hopt_eq]
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
  exact ⟨⟨hfeas, hmax⟩, fun A hA hle => indLexLe_antisymm hA.1 hfeas.1 (hmax A hA) hle⟩

/-- Universal odd half-circle span barrier: for every `n ≥ 3` and every nonempty odd-cardinality
subset `B ⊆ {0, ..., n - 1}` with `∑ k ∈ B, zeta n k = 0`, the arc span `max B - min B` satisfies
`n < 2 * (max B - min B)` (strictly exceeding a half-circle). -/
theorem odd_vanishing_span_gt_half {n : ℕ} (hn : 3 ≤ n) {B : Finset ℕ}
    (hsub : B ⊆ Finset.range n) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta n k = 0) :
    n < 2 * (B.max' hB - B.min' hB) := by
  by_contra hle
  set a := B.min' hB
  set b := B.max' hB
  have ha : a ∈ B := Finset.min'_mem B hB
  have hrot : ∑ k ∈ B, zeta n (k - a) = 0 := by
    have h1 : zeta n a * ∑ k ∈ B, zeta n (k - a) = 0 := by
      rw [Finset.mul_sum]
      have h2 : ∑ k ∈ B, zeta n a * zeta n (k - a) = ∑ k ∈ B, zeta n k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← zeta_add, Nat.add_sub_of_le (Finset.min'_le B k hk)]
      rw [h2, hsum]
    exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
  have him : ∑ k ∈ B, Real.sin (2 * Real.pi * ((k - a : ℕ) : ℝ) / (n : ℝ)) = 0 := by
    have h := congrArg Complex.im hrot
    simp only [Complex.zero_im, Complex.im_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : zeta n (k - a) =
        Complex.exp (((2 * Real.pi * ((k - a : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      unfold zeta; congr 1; push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_im]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnr : (0 : ℝ) < (n : ℝ) := by positivity
  have hnonneg : ∀ k ∈ B, 0 ≤ Real.sin (2 * Real.pi * ((k - a : ℕ) : ℝ) / (n : ℝ)) := by
    intro k hk
    have hkle : 2 * (k - a) ≤ n := by
      have h1 : k ≤ b := Finset.le_max' B k hk
      omega
    have hkler : 2 * ((k - a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkle
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hnr]
    nlinarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp him
  have hsub2 : ∀ k ∈ B, k = a ∨ 2 * (k - a) = n := by
    intro k hk
    by_cases hka : k = a
    · exact Or.inl hka
    · right
      have hkle : 2 * (k - a) ≤ n := by
        have h1 : k ≤ b := Finset.le_max' B k hk
        omega
      by_contra hne
      have hlt : 2 * (k - a) < n := by omega
      have hltr : 2 * ((k - a : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      have hpos : (0 : ℝ) < ((k - a : ℕ) : ℝ) := by
        have : a ≤ k := Finset.min'_le B k hk
        exact_mod_cast (show 0 < k - a by omega)
      have hsin_pos : 0 < Real.sin (2 * Real.pi * ((k - a : ℕ) : ℝ) / (n : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hnr).mpr (by nlinarith))
      linarith [hall_zero k hk]
  have hcard_le : B.card ≤ 2 := by
    have hsub_pair : B ⊆ {a, a + n / 2} := by
      intro k hk
      have hka : a ≤ k := Finset.min'_le B k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hsub2 k hk with rfl | h2
      · exact Or.inl rfl
      · right; omega
    exact le_trans (Finset.card_le_card hsub_pair) Finset.card_le_two
  have hcard1 : B.card = 1 := by
    rcases hodd with ⟨t, ht⟩
    have : B.Nonempty := hB
    have hpos := Finset.card_pos.mpr hB
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
  rw [Finset.sum_singleton] at hsum
  exact Complex.exp_ne_zero _ hsum

/-! ## Section 4: Complete `3`-smooth positive theorem (`n = 2^a * 3^b`) -/

private lemma cyclotomic_six_rat :
    Polynomial.cyclotomic 6 ℚ = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have h2 := Polynomial.cyclotomic_two ℚ
  have h3 : Polynomial.cyclotomic 3 ℚ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [Polynomial.cyclotomic_prime ℚ (p := 3), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have h1 := Polynomial.cyclotomic_one ℚ
  have hprod : ∏ i ∈ Nat.divisors 6, Polynomial.cyclotomic i ℚ = Polynomial.X ^ 6 - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num) ℚ
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd6 : d ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases d <;> omega
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.prod_singleton,
    (by norm_num : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    (by norm_num : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)), (by norm_num : (3 : ℕ) ∉ ({6} : Finset ℕ)),
    not_false_eq_true, h1, h2, h3] at hprod
  have hfac : Polynomial.X ^ 6 - (1 : Polynomial ℚ) =
      (Polynomial.X - 1) * ((Polynomial.X + 1) *
        ((Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X + 1))) := by
    ring
  rw [hfac] at hprod
  have hc1 : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hc2 : (Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℚ)
  have hc3 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
    rw [← h3]
    exact Polynomial.cyclotomic_ne_zero 3 ℚ
  exact mul_left_cancel₀ hc3 (mul_left_cancel₀ hc2 (mul_left_cancel₀ hc1 hprod))

/-- General radical expansion of cyclotomic polynomials over `ℚ`: if `n₀, d ≥ 1` and every prime
dividing `d` divides `n₀`, then `Φ_{d * n₀}(X) = Φ_{n₀}(X^d)`. -/
private lemma cyclotomic_radical_expand {n₀ d : ℕ} (hd : 0 < d)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ n₀) :
    Polynomial.cyclotomic (d * n₀) ℚ =
      Polynomial.expand ℚ d (Polynomial.cyclotomic n₀ ℚ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      rcases hpd with ⟨d', rfl⟩
      have hd'pos : 0 < d' := by
        have := hp.pos
        nlinarith
      have hd'lt : d' < p * d' := by
        have := hp.one_lt
        nlinarith
      have hpn₀ : p ∣ n₀ := hprimes p hp (dvd_mul_right p d')
      have hpd'n₀ : p ∣ d' * n₀ := dvd_mul_of_dvd_right hpn₀ d'
      have hrec : Polynomial.cyclotomic (d' * n₀) ℚ =
          Polynomial.expand ℚ d' (Polynomial.cyclotomic n₀ ℚ) :=
        ih d' hd'lt hd'pos (fun r hr hrd' => hprimes r hr (dvd_mul_of_dvd_right hrd' p))
      rw [mul_assoc, mul_comm p (d' * n₀),
        ← Polynomial.cyclotomic_expand_eq_cyclotomic hp hpd'n₀ ℚ, hrec,
        ← Polynomial.expand_mul]

/-- Exact cyclotomic polynomial for `3`-smooth multiples of `6`: for `q = 2^u * 3^v`,
`Φ_{6*q}(X) = X^{2*q} - X^q + 1`. -/
private lemma cyclotomic_threeSmooth (u v : ℕ) :
    let q := 2 ^ u * 3 ^ v
    Polynomial.cyclotomic (6 * q) ℚ = Polynomial.X ^ (2 * q) - Polynomial.X ^ q + 1 := by
  intro q
  have hq : 0 < q := by positivity
  have hpr : ∀ p : ℕ, Nat.Prime p → p ∣ q → p ∣ 6 := by
    intro p hp hpq
    rcases hp.dvd_mul.mp hpq with h2 | h3
    · have h : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [h]; norm_num
    · have h : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      rw [h]; norm_num
  rw [mul_comm 6 q, cyclotomic_radical_expand hq hpr, cyclotomic_six_rat]
  simp only [map_add, map_sub, map_pow, map_one, Polynomial.expand_X]
  rw [← pow_mul, mul_comm q 2]

private lemma rat_poly_dvd_cyclotomic_of_zeta_root {n : ℕ} (hn : 0 < n) {P : Polynomial ℚ}
    (hroot : Polynomial.aeval (zeta n 1) P = 0) :
    Polynomial.cyclotomic n ℚ ∣ P := by
  have hprim := isPrimitiveRoot_zeta hn
  rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hn]
  exact minpoly.dvd ℚ (zeta n 1) hroot

/-- Exact mod-`q` coset characterization of vanishing sums of `n`-th roots of unity for every
`3`-smooth multiple of `6` (`n = 6 * q`, `q = 2^u * 3^v`): a subset `A ⊆ range (6 * q)` satisfies
`∑ k ∈ A, zeta (6 * q) k = 0` if and only if on every residue class `c < q`, the indicators
`ind r = 1_{c + r*q ∈ A}` (`r ∈ {0, 1, 2, 3, 4, 5}`) satisfy
`ind 0 - ind 3 = ind 2 - ind 5` and `ind 2 - ind 5 = ind 4 - ind 1`. -/
theorem threeSmooth_vanishing_iff_cosets (u v : ℕ) {A : Finset ℕ}
    (hA : A ⊆ Finset.range (6 * (2 ^ u * 3 ^ v))) :
    let q := 2 ^ u * 3 ^ v
    let ind (c r : ℕ) : ℤ := if c + r * q ∈ A then 1 else 0
    (∑ k ∈ A, zeta (6 * q) k = 0) ↔
      ∀ c < q, ind c 0 - ind c 3 = ind c 2 - ind c 5 ∧
        ind c 2 - ind c 5 = ind c 4 - ind c 1 := by
  intro q ind
  have hq : 0 < q := by positivity
  set g : ℕ → ℚ := fun k => if k ∈ A then 1 else 0
  have hind : ∀ c r : ℕ, ((ind c r : ℤ) : ℚ) = g (c + r * q) := by
    intro c r
    simp only [ind, g]
    split_ifs <;> norm_num
  set P : Polynomial ℚ := ∑ k ∈ Finset.range (6 * q), Polynomial.C (g k) * Polynomial.X ^ k
  set R : Polynomial ℚ :=
    ∑ c ∈ Finset.range q,
      (Polynomial.C (g c - g (c + 3 * q) - g (c + 2 * q) + g (c + 5 * q)) * Polynomial.X ^ c +
       Polynomial.C (g (c + q) - g (c + 4 * q) + g (c + 2 * q) - g (c + 5 * q)) *
         Polynomial.X ^ (c + q))
  set Φ : Polynomial ℚ := Polynomial.X ^ (2 * q) - Polynomial.X ^ q + 1
  have hΦ : Polynomial.cyclotomic (6 * q) ℚ = Φ := cyclotomic_threeSmooth u v
  have hcong : ∃ Q : Polynomial ℚ, P = Φ * Q + R := by
    have hsplit : P = ∑ c ∈ Finset.range q, ∑ r ∈ Finset.range 6,
        Polynomial.C (g (c + r * q)) * Polynomial.X ^ (c + r * q) := by
      dsimp [P]
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => p.1 + p.2 * q) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hc := Finset.mem_range.mp h1
        have hr := Finset.mem_range.mp h2
        exact Finset.mem_range.mpr (by nlinarith)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨h1, _⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨h2, _⟩
        have hc1 := Finset.mem_range.mp h1
        have hc2 := Finset.mem_range.mp h2
        have hce : p₁.1 = p₂.1 := by
          have := congrArg (· % q) heq
          simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at this
          exact this
        have hre : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right hq (by omega)
        cases p₁; cases p₂; simp_all
      · intro k hk
        have hlt := Finset.mem_range.mp hk
        refine ⟨⟨k % q, k / q⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt k hq),
           Finset.mem_range.mpr (by exact Nat.div_lt_of_lt_mul (by linarith))⟩, ?_⟩
        dsimp
        rw [add_comm, mul_comm (k / q) q, Nat.div_add_mod]
    have hterm : ∀ c : ℕ,
        (∑ r ∈ Finset.range 6, Polynomial.C (g (c + r * q)) * Polynomial.X ^ (c + r * q)) =
        Φ * (Polynomial.C (g (c + 2 * q)) * Polynomial.X ^ c +
             Polynomial.C (g (c + 3 * q)) * (Polynomial.X ^ (c + q) + Polynomial.X ^ c) +
             Polynomial.C (g (c + 4 * q)) *
               (Polynomial.X ^ (c + 2 * q) + Polynomial.X ^ (c + q)) +
             Polynomial.C (g (c + 5 * q)) *
               (Polynomial.X ^ (c + 3 * q) + Polynomial.X ^ (c + 2 * q) - Polynomial.X ^ c)) +
        (Polynomial.C (g c - g (c + 3 * q) - g (c + 2 * q) + g (c + 5 * q)) * Polynomial.X ^ c +
         Polynomial.C (g (c + q) - g (c + 4 * q) + g (c + 2 * q) - g (c + 5 * q)) *
           Polynomial.X ^ (c + q)) := by
      intro c
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Φ, zero_mul, one_mul, add_zero,
        pow_add, pow_mul', map_add, map_sub]
      ring
    refine ⟨∑ c ∈ Finset.range q,
        (Polynomial.C (g (c + 2 * q)) * Polynomial.X ^ c +
         Polynomial.C (g (c + 3 * q)) * (Polynomial.X ^ (c + q) + Polynomial.X ^ c) +
         Polynomial.C (g (c + 4 * q)) * (Polynomial.X ^ (c + 2 * q) + Polynomial.X ^ (c + q)) +
         Polynomial.C (g (c + 5 * q)) *
           (Polynomial.X ^ (c + 3 * q) + Polynomial.X ^ (c + 2 * q) - Polynomial.X ^ c)), ?_⟩
    rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => hterm c
  rcases hcong with ⟨Q, hPQR⟩
  have hP_eval : Polynomial.aeval (zeta (6 * q) 1) P = ∑ k ∈ A, zeta (6 * q) k := by
    dsimp [P, g]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      ← zeta_eq_pow]
    have hfilt : (Finset.range (6 * q)).filter (fun k => k ∈ A) = A := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
    conv_rhs => rw [← hfilt]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hΦ_eval : Polynomial.aeval (zeta (6 * q) 1) Φ = 0 := by
    rw [← hΦ]
    have hprim := isPrimitiveRoot_zeta (n := 6 * q) (by omega)
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprim (by omega)]
    exact minpoly.aeval ℚ (zeta (6 * q) 1)
  have hR_coeff_lo : ∀ c < q,
      R.coeff c = g c - g (c + 3 * q) - g (c + 2 * q) + g (c + 5 * q) := by
    intro c hc
    dsimp [R]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single c]
    · have hne : c ≠ c + q := by omega
      rw [if_pos rfl, if_neg hne]; ring
    · intro b hb hbc
      have hblt := Finset.mem_range.mp hb
      have h1 : c ≠ b := hbc.symm
      have h2 : c ≠ b + q := by omega
      rw [if_neg h1, if_neg h2]; ring
    · intro habs
      exact False.elim (habs (Finset.mem_range.mpr hc))
  have hR_coeff_hi : ∀ c < q,
      R.coeff (c + q) = g (c + q) - g (c + 4 * q) + g (c + 2 * q) - g (c + 5 * q) := by
    intro c hc
    dsimp [R]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single c]
    · have hne : c + q ≠ c := by omega
      rw [if_neg hne, if_pos rfl]; ring
    · intro b hb hbc
      have hblt := Finset.mem_range.mp hb
      have h1 : c + q ≠ b := by omega
      have h2 : c + q ≠ b + q := by omega
      rw [if_neg h1, if_neg h2]; ring
    · intro habs
      exact False.elim (habs (Finset.mem_range.mpr hc))
  constructor
  · intro hsum
    have hR_dvd : Φ ∣ R := by
      have hP_dvd : Φ ∣ P := by
        rw [← hΦ]
        exact rat_poly_dvd_cyclotomic_of_zeta_root (by omega) (hP_eval.trans hsum)
      have hR_eq : R = P - Φ * Q := by linear_combination -hPQR
      rw [hR_eq]
      exact dvd_sub hP_dvd (dvd_mul_right Φ Q)
    have hR0 : R = 0 := by
      by_contra hRne
      have hdeg_le : R.natDegree < 2 * q := by
        refine (Polynomial.natDegree_lt_iff_degree_lt hRne).mpr ?_
        dsimp [R]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * q))).mpr ?_
        intro c hc
        have hclt := Finset.mem_range.mp hc
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
          exact WithBot.coe_lt_coe.mpr (show c < 2 * q by omega)
        · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
          exact WithBot.coe_lt_coe.mpr (show c + q < 2 * q by omega)
      have hΦdeg : Φ.natDegree = 2 * q := by
        have hd2 : (Polynomial.X ^ (2 * q) : Polynomial ℚ).natDegree = 2 * q :=
          Polynomial.natDegree_X_pow (2 * q)
        have hd1 : (Polynomial.X ^ q : Polynomial ℚ).natDegree = q :=
          Polynomial.natDegree_X_pow q
        have hlt_deg : (Polynomial.X ^ q : Polynomial ℚ).natDegree <
            (Polynomial.X ^ (2 * q) : Polynomial ℚ).natDegree := by
          rw [hd1, hd2]; omega
        have h1 : (Polynomial.X ^ (2 * q) - Polynomial.X ^ q : Polynomial ℚ).natDegree = 2 * q :=
          (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg).trans hd2
        dsimp [Φ]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [h1, Polynomial.natDegree_one]; omega), h1]
      have hle := Polynomial.natDegree_le_of_dvd hR_dvd hRne
      omega
    intro c hc
    have hlo : g c - g (c + 3 * q) - g (c + 2 * q) + g (c + 5 * q) = 0 := by
      rw [← hR_coeff_lo c hc, hR0, Polynomial.coeff_zero]
    have hhi : g (c + q) - g (c + 4 * q) + g (c + 2 * q) - g (c + 5 * q) = 0 := by
      rw [← hR_coeff_hi c hc, hR0, Polynomial.coeff_zero]
    have h1q : ((ind c 0 - ind c 3 : ℤ) : ℚ) = ((ind c 2 - ind c 5 : ℤ) : ℚ) := by
      push_cast
      simp only [hind, zero_mul, add_zero]
      linarith
    have h2q : ((ind c 2 - ind c 5 : ℤ) : ℚ) = ((ind c 4 - ind c 1 : ℤ) : ℚ) := by
      push_cast
      simp only [hind, one_mul]
      linarith
    exact ⟨by exact_mod_cast h1q, by exact_mod_cast h2q⟩
  · intro hcos
    have hR0 : R = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hclt := Finset.mem_range.mp hc
      rcases hcos c hclt with ⟨h1, h2⟩
      have h1q : ((ind c 0 : ℚ) - (ind c 3 : ℚ)) = (ind c 2 : ℚ) - (ind c 5 : ℚ) := by
        exact_mod_cast h1
      have h2q : ((ind c 2 : ℚ) - (ind c 5 : ℚ)) = (ind c 4 : ℚ) - (ind c 1 : ℚ) := by
        exact_mod_cast h2
      simp only [hind, zero_mul, add_zero] at h1q h2q
      rw [one_mul] at h2q
      have hc1 : g c - g (c + 3 * q) - g (c + 2 * q) + g (c + 5 * q) = 0 := by linarith
      have hc2 : g (c + q) - g (c + 4 * q) + g (c + 2 * q) - g (c + 5 * q) = 0 := by linarith
      simp [hc1, hc2]
    rw [← hP_eval, hPQR, hR0, add_zero, map_mul, hΦ_eval, zero_mul]

private lemma valid_z6_slice_props {S : Finset (Fin 6)}
    (h1 : (if (0 : Fin 6) ∈ S then (1 : ℤ) else 0) - (if (3 : Fin 6) ∈ S then 1 else 0) =
          (if (2 : Fin 6) ∈ S then 1 else 0) - (if (5 : Fin 6) ∈ S then 1 else 0))
    (h2 : (if (2 : Fin 6) ∈ S then (1 : ℤ) else 0) - (if (5 : Fin 6) ∈ S then 1 else 0) =
          (if (4 : Fin 6) ∈ S then 1 else 0) - (if (1 : Fin 6) ∈ S then 1 else 0)) :
    ((0 : Fin 6) ∈ S → 2 ≤ S.card) ∧
    ((1 : Fin 6) ∈ S → 2 ≤ S.card) ∧
    ((0 : Fin 6) ∈ S → (1 : Fin 6) ∈ S → 4 ≤ S.card ∧ Even S.card) ∧
    ((0 : Fin 6) ∈ S → (2 : Fin 6) ∈ S → 3 ≤ S.card ∧ (Even S.card → 4 ≤ S.card)) ∧
    ((0 : Fin 6) ∈ S → (1 : Fin 6) ∈ S → (2 : Fin 6) ∈ S → S = Finset.univ ∧ S.card = 6) ∧
    (Odd S.card → S = {0, 2, 4} ∨ S = {1, 3, 5}) ∧
    ((0 : Fin 6) ∈ S → S.card = 2 → S = {0, 3}) ∧
    ((0 : Fin 6) ∈ S → (1 : Fin 6) ∈ S → S.card = 4 → S = {0, 1, 3, 4}) := by
  have hcard : S.card =
      (if (0 : Fin 6) ∈ S then 1 else 0) + (if (1 : Fin 6) ∈ S then 1 else 0) +
      (if (2 : Fin 6) ∈ S then 1 else 0) + (if (3 : Fin 6) ∈ S then 1 else 0) +
      (if (4 : Fin 6) ∈ S then 1 else 0) + (if (5 : Fin 6) ∈ S then 1 else 0) := by
    have huniv : S = (Finset.univ : Finset (Fin 6)).filter (fun r => r ∈ S) := by
      ext r; simp
    conv_lhs => rw [huniv]
    rw [Finset.card_filter, Fin.sum_univ_six]
  have hext : ∀ T : Finset (Fin 6),
      ((0 : Fin 6) ∈ S ↔ (0 : Fin 6) ∈ T) → ((1 : Fin 6) ∈ S ↔ (1 : Fin 6) ∈ T) →
      ((2 : Fin 6) ∈ S ↔ (2 : Fin 6) ∈ T) → ((3 : Fin 6) ∈ S ↔ (3 : Fin 6) ∈ T) →
      ((4 : Fin 6) ∈ S ↔ (4 : Fin 6) ∈ T) → ((5 : Fin 6) ∈ S ↔ (5 : Fin 6) ∈ T) →
      S = T := by
    intro T g0 g1 g2 g3 g4 g5
    ext ⟨r, hr⟩
    interval_cases r
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  have hS024 : ((0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∉ S ∧ (2 : Fin 6) ∈ S ∧
      (3 : Fin 6) ∉ S ∧ (4 : Fin 6) ∈ S ∧ (5 : Fin 6) ∉ S) → S = {0, 2, 4} := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    apply hext {0, 2, 4} <;> simp [a0, a1, a2, a3, a4, a5, Fin.ext_iff]
  have hS135 : ((0 : Fin 6) ∉ S ∧ (1 : Fin 6) ∈ S ∧ (2 : Fin 6) ∉ S ∧
      (3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∉ S ∧ (5 : Fin 6) ∈ S) → S = {1, 3, 5} := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    apply hext {1, 3, 5} <;> simp [a0, a1, a2, a3, a4, a5, Fin.ext_iff]
  have hS03 : ((0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∉ S ∧ (2 : Fin 6) ∉ S ∧
      (3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∉ S ∧ (5 : Fin 6) ∉ S) → S = {0, 3} := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    apply hext {0, 3} <;> simp [a0, a1, a2, a3, a4, a5, Fin.ext_iff]
  have hS0134 : ((0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∈ S ∧ (2 : Fin 6) ∉ S ∧
      (3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S ∧ (5 : Fin 6) ∉ S) → S = {0, 1, 3, 4} := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    apply hext {0, 1, 3, 4} <;> simp [a0, a1, a2, a3, a4, a5, Fin.ext_iff]
  have hSuniv : ((0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∈ S ∧ (2 : Fin 6) ∈ S ∧
      (3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S ∧ (5 : Fin 6) ∈ S) → S = Finset.univ := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    apply hext Finset.univ <;> simp [a0, a1, a2, a3, a4, a5]
  refine ⟨fun g0 => ?_, fun g1 => ?_, fun g0 g1 => ?_, fun g0 g2 => ?_,
    fun g0 g1 g2 => ?_, fun ⟨w, hw⟩ => ?_, fun g0 gc => ?_, fun g0 g1 gc => ?_⟩
  · by_cases m1 : (1 : Fin 6) ∈ S <;> by_cases m2 : (2 : Fin 6) ∈ S <;>
      by_cases m3 : (3 : Fin 6) ∈ S <;> by_cases m4 : (4 : Fin 6) ∈ S <;>
      by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, m1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;> omega
  · by_cases m0 : (0 : Fin 6) ∈ S <;> by_cases m2 : (2 : Fin 6) ∈ S <;>
      by_cases m3 : (3 : Fin 6) ∈ S <;> by_cases m4 : (4 : Fin 6) ∈ S <;>
      by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [m0, g1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;> omega
  · by_cases m2 : (2 : Fin 6) ∈ S <;> by_cases m3 : (3 : Fin 6) ∈ S <;>
      by_cases m4 : (4 : Fin 6) ∈ S <;> by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, g1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first | omega | exact ⟨by omega, ⟨S.card / 2, by omega⟩⟩
  · by_cases m1 : (1 : Fin 6) ∈ S <;> by_cases m3 : (3 : Fin 6) ∈ S <;>
      by_cases m4 : (4 : Fin 6) ∈ S <;> by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, m1, g2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first | omega | exact ⟨by omega, fun ⟨w, hw⟩ => by omega⟩
  · by_cases m3 : (3 : Fin 6) ∈ S <;> by_cases m4 : (4 : Fin 6) ∈ S <;>
      by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, g1, g2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first | omega | exact ⟨hSuniv ⟨g0, g1, g2, m3, m4, m5⟩, by omega⟩
  · by_cases m0 : (0 : Fin 6) ∈ S <;> by_cases m1 : (1 : Fin 6) ∈ S <;>
      by_cases m2 : (2 : Fin 6) ∈ S <;> by_cases m3 : (3 : Fin 6) ∈ S <;>
      by_cases m4 : (4 : Fin 6) ∈ S <;> by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [m0, m1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first
        | omega
        | exact Or.inl (hS024 ⟨m0, m1, m2, m3, m4, m5⟩)
        | exact Or.inr (hS135 ⟨m0, m1, m2, m3, m4, m5⟩)
  · by_cases m1 : (1 : Fin 6) ∈ S <;> by_cases m2 : (2 : Fin 6) ∈ S <;>
      by_cases m3 : (3 : Fin 6) ∈ S <;> by_cases m4 : (4 : Fin 6) ∈ S <;>
      by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, m1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first | omega | exact hS03 ⟨g0, m1, m2, m3, m4, m5⟩
  · by_cases m2 : (2 : Fin 6) ∈ S <;> by_cases m3 : (3 : Fin 6) ∈ S <;>
      by_cases m4 : (4 : Fin 6) ∈ S <;> by_cases m5 : (5 : Fin 6) ∈ S <;>
      simp only [g0, g1, m2, m3, m4, m5, ↓reduceIte] at h1 h2 hcard <;>
      first | omega | exact hS0134 ⟨g0, g1, m2, m3, m4, m5⟩

private lemma sum_eq_imp_all_eq {q : ℕ} {f g : ℕ → ℕ}
    (hle : ∀ c ∈ Finset.range q, g c ≤ f c)
    (hsum : ∑ c ∈ Finset.range q, f c = ∑ c ∈ Finset.range q, g c) :
    ∀ c ∈ Finset.range q, f c = g c := by
  intro c hc
  have hsub : ∑ i ∈ Finset.range q, (f i - g i) = 0 := by
    have hadd : ∑ i ∈ Finset.range q, (g i + (f i - g i)) = ∑ i ∈ Finset.range q, f i :=
      Finset.sum_congr rfl fun i hi => Nat.add_sub_of_le (hle i hi)
    rw [Finset.sum_add_distrib] at hadd
    omega
  have h0 := (Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc).trans (le_of_eq hsub)))
  have := hle c hc
  omega

private lemma coset_mem_opt_iff {q t c : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3) (hc : c < q)
    (r : Fin 6) :
    (c + r.val * q ∈ oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)) ↔
      (if t < q then
        if c = 0 then r ∈ ({0, 2, 4} : Finset (Fin 6))
        else if c ≤ t then r ∈ ({0, 3} : Finset (Fin 6))
        else False
      else if t ≤ 2 * q - 2 then
        if c ≤ t - q then r ∈ ({0, 1, 3, 4} : Finset (Fin 6))
        else if c = t - q + 1 then r ∈ ({0, 2, 4} : Finset (Fin 6))
        else r ∈ ({0, 3} : Finset (Fin 6))
      else
        if c ≤ t - (2 * q - 1) then True
        else if c < q - 1 then r ∈ ({0, 1, 3, 4} : Finset (Fin 6))
        else r ∈ ({0, 2, 4} : Finset (Fin 6))) := by
  rw [oddCandidate_opt_closed_form hq ht]
  have hmem : ∀ (T P : Finset ℕ),
      c + r.val * q ∈ T ∪ P ∪ P.image (fun i => i + 3 * q) ↔
        c + r.val * q ∈ T ∨ c + r.val * q ∈ P ∨
        (3 ≤ r.val ∧ c + (r.val - 3) * q ∈ P) := by
    intro T P
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ((hT | hP) | ⟨a, ha, heq⟩)
      · exact Or.inl hT
      · exact Or.inr (Or.inl hP)
      · right; right
        have hr3 : 3 ≤ r.val := by nlinarith
        have haeq : a = c + (r.val - 3) * q := by
          have : (r.val - 3) * q + 3 * q = r.val * q := by
            rw [← add_mul, Nat.sub_add_cancel hr3]
          omega
        exact ⟨hr3, haeq ▸ ha⟩
    · rintro (hT | hP | ⟨hr3, hP⟩)
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hP)
      · right
        refine ⟨c + (r.val - 3) * q, hP, ?_⟩
        have : (r.val - 3) * q + 3 * q = r.val * q := by
          rw [← add_mul, Nat.sub_add_cancel hr3]
        omega
  rw [hmem]
  rcases r with ⟨rv, hrv⟩
  have hv0 : (0 : Fin 6).val = 0 := rfl
  have hv1 : (1 : Fin 6).val = 1 := rfl
  have hv2 : (2 : Fin 6).val = 2 := rfl
  have hv3 : (3 : Fin 6).val = 3 := rfl
  have hv4 : (4 : Fin 6).val = 4 := rfl
  by_cases h1 : t < q
  · simp only [optTriangleIndex, if_pos h1, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico, Fin.ext_iff, hv0, hv2, hv3, hv4]
    split_ifs <;> interval_cases rv <;> first | omega | (rw [iff_false]; omega)
  · by_cases h2 : t ≤ 2 * q - 2
    · simp only [optTriangleIndex, if_neg h1, if_pos h2, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_range, Fin.ext_iff, hv0, hv1, hv2, hv3, hv4]
      split_ifs <;> interval_cases rv <;> omega
    · simp only [optTriangleIndex, if_neg h1, if_neg h2, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_range, Fin.ext_iff, hv0, hv1, hv2, hv3, hv4]
      split_ifs <;> interval_cases rv <;> first | omega | (rw [iff_true]; omega)

/-- Unique lexicographic optimality of `A*(n, m)` for all odd `m ∈ {3, ..., n - 3}` and all
`3`-smooth orders `n = 6 * (2^u * 3^v)`. -/
theorem threeSmooth_odd_unique_lexMax (u v : ℕ) {t : ℕ}
    (ht : t ≤ 3 * (2 ^ u * 3 ^ v) - 3) :
    let q := 2 ^ u * 3 ^ v
    let A₀ := oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)
    IsLexMax (6 * q) (2 * t + 3) A₀ ∧
      ∀ A : Finset ℕ, IsFeasible (6 * q) (2 * t + 3) A → IndLexLe (6 * q) A₀ A → A = A₀ := by
  intro q A₀
  have hq : 0 < q := by positivity
  have hk_lt : optTriangleIndex q t < 2 * q := by
    dsimp [optTriangleIndex]; split_ifs <;> omega
  have hfeas : IsFeasible (6 * q) (2 * t + 3) A₀ :=
    oddCandidate_isFeasible (by omega) ⟨q, rfl⟩ (by omega) (by omega) ⟨t + 1, by ring⟩ (by omega)
  have hmax : ∀ A : Finset ℕ, IsFeasible (6 * q) (2 * t + 3) A → IndLexLe (6 * q) A A₀ := by
    intro A hA
    by_contra hnot
    rcases (indLexLe_not_iff_indLexLt (6 * q) A A₀).mp hnot with ⟨j, hj, hprev, hjnot, hjA⟩
    have hcos := (threeSmooth_vanishing_iff_cosets u v hA.1).mp hA.2.2
    set S : ℕ → Finset (Fin 6) := fun c =>
      Finset.univ.filter (fun r : Fin 6 => c + r.val * q ∈ A)
    have hmemS : ∀ c (r : Fin 6), r ∈ S c ↔ c + r.val * q ∈ A := by
      intro c r; simp [S]
    have hS_valid : ∀ c < q,
        ((0 : Fin 6) ∈ S c → 2 ≤ (S c).card) ∧
        ((1 : Fin 6) ∈ S c → 2 ≤ (S c).card) ∧
        ((0 : Fin 6) ∈ S c → (1 : Fin 6) ∈ S c → 4 ≤ (S c).card ∧ Even (S c).card) ∧
        ((0 : Fin 6) ∈ S c → (2 : Fin 6) ∈ S c →
          3 ≤ (S c).card ∧ (Even (S c).card → 4 ≤ (S c).card)) ∧
        ((0 : Fin 6) ∈ S c → (1 : Fin 6) ∈ S c → (2 : Fin 6) ∈ S c →
          S c = Finset.univ ∧ (S c).card = 6) ∧
        (Odd (S c).card → S c = {0, 2, 4} ∨ S c = {1, 3, 5}) ∧
        ((0 : Fin 6) ∈ S c → (S c).card = 2 → S c = {0, 3}) ∧
        ((0 : Fin 6) ∈ S c → (1 : Fin 6) ∈ S c → (S c).card = 4 → S c = {0, 1, 3, 4}) := by
      intro c hc
      rcases hcos c hc with ⟨g1, g2⟩
      apply valid_z6_slice_props
      · simpa [hmemS] using g1
      · simpa [hmemS] using g2
    have hsum_card : ∑ c ∈ Finset.range q, (S c).card = 2 * t + 3 := by
      rw [← hA.2.1]
      have hbij : (Finset.biUnion (Finset.range q)
          (fun c => (S c).image (fun r : Fin 6 => c + r.val * q))) = A := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, hmemS]
        constructor
        · rintro ⟨c, _, r, hkA, rfl⟩
          exact hkA
        · intro hkA
          have hklt := Finset.mem_range.mp (hA.1 hkA)
          have hdiv : k / q < 6 := Nat.div_lt_of_lt_mul (by linarith)
          refine ⟨k % q, Nat.mod_lt k hq, ⟨k / q, hdiv⟩, ?_, ?_⟩
          · dsimp; rwa [add_comm, mul_comm (k / q) q, Nat.div_add_mod]
          · dsimp; rw [add_comm, mul_comm (k / q) q, Nat.div_add_mod]
      conv_rhs => rw [← hbij]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        exact (Finset.card_image_of_injective _ fun r₁ r₂ h =>
          Fin.ext (Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h))).symm
      · intro c₁ hc₁ c₂ hc₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        rcases Finset.mem_image.mp hk₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hk₂ with ⟨r₂, _, heq⟩
        have hc1 := Finset.mem_range.mp hc₁
        have hc2 := Finset.mem_range.mp hc₂
        have := congrArg (· % q) heq
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at this
        exact hne this.symm
    obtain ⟨c₀, hc₀, hodd₀⟩ : ∃ c₀ < q, Odd (S c₀).card := by
      by_contra hall
      have heven : Even (∑ c ∈ Finset.range q, (S c).card) :=
        Nat.even_iff.mpr (by
          rw [Finset.sum_nat_mod]
          have hz : ∀ c ∈ Finset.range q, (S c).card % 2 = 0 := fun c hc =>
            Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun ho =>
              hall ⟨c, Finset.mem_range.mp hc, ho⟩)
          rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, Nat.zero_mod])
      rw [hsum_card] at heven
      rcases heven with ⟨w, hw⟩
      omega
    have hcard_024 : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
    have hcard_135 : ({1, 3, 5} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
    have hcard₀ : (S c₀).card = 3 := by
      rcases (hS_valid c₀ hc₀).2.2.2.2.2.1 hodd₀ with h | h
      · rw [h]; exact hcard_024
      · rw [h]; exact hcard_135
    have hnot01_c₀ : ¬ ((0 : Fin 6) ∈ S c₀ ∧ (1 : Fin 6) ∈ S c₀) := by
      rintro ⟨g0, g1⟩
      rcases ((hS_valid c₀ hc₀).2.2.1 g0 g1).2 with ⟨w, hw⟩
      omega
    have hlead := oddCandidate_opt_leading_ones hq ht
    change Finset.range (min (t + 1) (2 * q - 1)) ⊆ A₀ ∧ _ at hlead
    have hcf := oddCandidate_opt_closed_form hq ht
    change A₀ = _ at hcf
    have hsame_cosets : (∀ c < q, ∀ r : Fin 6, r ∈ S c ↔ c + r.val * q ∈ A₀) → False := by
      intro hall
      have hdiv : j / q < 6 := Nat.div_lt_of_lt_mul (by linarith)
      have hmod : j % q < q := Nat.mod_lt j hq
      have hiff := hall (j % q) hmod ⟨j / q, hdiv⟩
      rw [hmemS] at hiff
      dsimp at hiff
      rw [add_comm, mul_comm (j / q) q, Nat.div_add_mod] at hiff
      exact hjnot (hiff.mp hjA)
    by_cases h1 : t < q
    · have hj_ge : t + 1 ≤ j := by
        by_contra hlt
        exact hjnot (hlead.1 (Finset.mem_range.mpr (by omega)))
      have h0_le : ∀ c ≤ t, (0 : Fin 6) ∈ S c := by
        intro c hc
        rw [hmemS]; dsimp; rw [zero_mul, add_zero]
        exact (hprev c (by omega)).mp (hlead.1 (Finset.mem_range.mpr (by omega)))
      by_cases hjq : j < q
      · set g : ℕ → ℕ := fun c =>
          (if c ≤ t then 2 else 0) + (if c = j then 2 else 0) +
          (if c = c₀ then 1 else 0)
        have hj0 : (0 : Fin 6) ∈ S j := by
          rw [hmemS]; dsimp; rw [zero_mul, add_zero]; exact hjA
        have hle : ∀ c ∈ Finset.range q, g c ≤ (S c).card := by
          intro c hc
          have hclt := Finset.mem_range.mp hc
          dsimp [g]
          by_cases hct : c ≤ t
          · have hcj : c ≠ j := by omega
            have h2 := (hS_valid c hclt).1 (h0_le c hct)
            rw [if_pos hct, if_neg hcj]
            split_ifs with hc0
            · subst hc0; omega
            · omega
          · rw [if_neg hct]
            by_cases hcj : c = j
            · subst hcj
              have h2 := (hS_valid c hclt).1 hj0
              rw [if_pos rfl]
              split_ifs with hc0
              · subst hc0; omega
              · omega
            · rw [if_neg hcj]
              split_ifs with hc0
              · subst hc0; omega
              · omega
        have hgsum : ∑ c ∈ Finset.range q, g c = 2 * t + 5 := by
          dsimp [g]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hjq, hc₀,
            ↓reduceIte]
          have hsub : (Finset.range q).filter (fun c => c ≤ t) = Finset.range (t + 1) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
          omega
        have := Finset.sum_le_sum hle
        omega
      · by_cases hj2q : j < 2 * q
        · set cj := j - q
          have hcj_lt : cj < q := by omega
          have hj1 : (1 : Fin 6) ∈ S cj := by
            rw [hmemS]; dsimp; rw [one_mul, show cj + q = j by omega]; exact hjA
          set g : ℕ → ℕ := fun c =>
            (if c ≤ t then 2 else 0) + (if c = cj then 2 else 0) +
            (if c = c₀ then 1 else 0)
          have hle : ∀ c ∈ Finset.range q, g c ≤ (S c).card := by
            intro c hc
            have hclt := Finset.mem_range.mp hc
            dsimp [g]
            by_cases hct : c ≤ t
            · rw [if_pos hct]
              by_cases hccj : c = cj
              · have h4 := ((hS_valid c hclt).2.2.1 (h0_le c hct) (hccj ▸ hj1)).1
                have hne0 : c ≠ c₀ := fun h => hnot01_c₀ (h ▸ ⟨h0_le c hct, hccj ▸ hj1⟩)
                rw [if_pos hccj, if_neg hne0]; omega
              · rw [if_neg hccj]
                have h2 := (hS_valid c hclt).1 (h0_le c hct)
                split_ifs with hc0
                · subst hc0; omega
                · omega
            · rw [if_neg hct]
              by_cases hccj : c = cj
              · have h2 := (hS_valid c hclt).2.1 (hccj ▸ hj1)
                rw [if_pos hccj]
                split_ifs with hc0
                · subst hc0; omega
                · omega
              · rw [if_neg hccj]
                split_ifs with hc0
                · subst hc0; omega
                · omega
          have hgsum : ∑ c ∈ Finset.range q, g c = 2 * t + 5 := by
            dsimp [g]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hcj_lt, hc₀,
              ↓reduceIte]
            have hsub : (Finset.range q).filter (fun c => c ≤ t) = Finset.range (t + 1) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
              Finset.card_range, smul_eq_mul]
            omega
          have := Finset.sum_le_sum hle
          omega
        · have h2q_mem : 2 * q ∈ A₀ := by
            rw [hcf]; simp [optTriangleIndex, if_pos h1]
          have hj_gt : 2 * q < j := lt_of_le_of_ne (by omega) (fun h => hjnot (h ▸ h2q_mem))
          have h2_0 : (2 : Fin 6) ∈ S 0 := by
            rw [hmemS]; dsimp; rw [zero_add]
            exact (hprev (2 * q) hj_gt).mp h2q_mem
          have h1_none : ∀ c < q, (1 : Fin 6) ∉ S c := by
            intro c hc hmem
            rw [hmemS] at hmem; dsimp at hmem; rw [one_mul] at hmem
            have hA0 := (hprev (c + q) (by omega)).mpr hmem
            rw [hcf] at hA0
            simp only [optTriangleIndex, if_pos h1, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico, Finset.mem_image] at hA0
            rcases hA0 with (((h | h | h) | h) | ⟨a, _, h⟩) <;> omega
          have h0_gt : ∀ c, t < c → c < q → (0 : Fin 6) ∉ S c := by
            intro c hct hc hmem
            rw [hmemS] at hmem; dsimp at hmem; rw [zero_mul, add_zero] at hmem
            have hA0 := (hprev c (by omega)).mpr hmem
            rw [hcf] at hA0
            simp only [optTriangleIndex, if_pos h1, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico, Finset.mem_image] at hA0
            rcases hA0 with (((h | h | h) | h) | ⟨a, _, h⟩) <;> omega
          have hSc₀ : S c₀ = {0, 2, 4} := by
            rcases (hS_valid c₀ hc₀).2.2.2.2.2.1 hodd₀ with h | h
            · exact h
            · exfalso; apply h1_none c₀ hc₀; rw [h]; simp
          have hc₀_le : c₀ ≤ t := by
            by_contra hgt
            apply h0_gt c₀ (by omega) hc₀
            rw [hSc₀]; simp
          have hc₀_zero : c₀ = 0 := by
            by_contra hne0
            have h4_0 : 4 ≤ (S 0).card := by
              by_cases ho : Odd (S 0).card
              · rcases (hS_valid 0 hq).2.2.2.2.2.1 ho with h0s | h0s
                · set g : ℕ → ℕ := fun c =>
                    (if c ≤ t then 2 else 0) + (if c = 0 then 1 else 0) +
                    (if c = c₀ then 1 else 0)
                  exfalso
                  have h03 : (S 0).card = 3 := by rw [h0s]; exact hcard_024
                  have hodd_other : ∃ c₁ < q, c₁ ≠ 0 ∧ c₁ ≠ c₀ ∧ Odd (S c₁).card := by
                    by_contra hno
                    have hev : Even (∑ c ∈ ((Finset.range q).erase 0).erase c₀, (S c).card) :=
                      Nat.even_iff.mpr (by
                        rw [Finset.sum_nat_mod]
                        have hz :
                            ∀ c ∈ ((Finset.range q).erase 0).erase c₀, (S c).card % 2 = 0 := by
                          intro c hc
                          simp only [Finset.mem_erase, Finset.mem_range] at hc
                          exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun ho' =>
                            hno ⟨c, hc.2.2, hc.2.1, hc.1, ho'⟩)
                        rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, Nat.zero_mod])
                    have hmem0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq
                    have hmemc : c₀ ∈ (Finset.range q).erase 0 :=
                      Finset.mem_erase.mpr ⟨hne0, Finset.mem_range.mpr hc₀⟩
                    have hsp : ∑ c ∈ Finset.range q, (S c).card =
                        (S 0).card + (S c₀).card +
                        ∑ c ∈ ((Finset.range q).erase 0).erase c₀, (S c).card := by
                      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemc,
                        add_assoc]
                    rw [hsum_card, h03, hcard₀] at hsp
                    rcases hev with ⟨w, hw⟩; omega
                  rcases hodd_other with ⟨c₁, hc₁, hc₁0, hc₁c, ho₁⟩
                  have hc₁3 : (S c₁).card = 3 := by
                    rcases (hS_valid c₁ hc₁).2.2.2.2.2.1 ho₁ with h | h
                    · rw [h]; exact hcard_024
                    · rw [h]; exact hcard_135
                  set g' : ℕ → ℕ := fun c =>
                    (if c ≤ t then 2 else 0) + (if c = 0 then 1 else 0) +
                    (if c = c₀ then 1 else 0) + (if c = c₁ then 1 else 0)
                  have hle' : ∀ c ∈ Finset.range q, g' c ≤ (S c).card := by
                    intro c hc
                    have hclt := Finset.mem_range.mp hc
                    dsimp [g']
                    by_cases z1 : c = 0
                    · rw [z1, if_pos rfl, if_neg (Ne.symm hne0), if_neg (Ne.symm hc₁0),
                        if_pos (Nat.zero_le t), h03]
                    · by_cases z2 : c = c₀
                      · rw [z2, if_neg hne0, if_pos rfl, if_neg (Ne.symm hc₁c), if_pos hc₀_le,
                          hcard₀]
                      · by_cases z3 : c = c₁
                        · rw [z3, if_neg hc₁0, if_neg hc₁c, if_pos rfl, hc₁3]
                          split_ifs <;> omega
                        · rw [if_neg z1, if_neg z2, if_neg z3]
                          by_cases hct : c ≤ t
                          · have := (hS_valid c hclt).1 (h0_le c hct); rw [if_pos hct]; omega
                          · rw [if_neg hct]; exact Nat.zero_le _
                  have hg'sum : ∑ c ∈ Finset.range q, g' c = 2 * t + 5 := by
                    dsimp [g']
                    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hq,
                      hc₀, hc₁, ↓reduceIte]
                    have hsub :
                        (Finset.range q).filter (fun c => c ≤ t) = Finset.range (t + 1) := by
                      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
                      Finset.card_range, smul_eq_mul]
                    omega
                  have := Finset.sum_le_sum hle'
                  omega
                · exfalso; apply h1_none 0 hq; rw [h0s]; simp
              · exact ((hS_valid 0 hq).2.2.2.1 (h0_le 0 (by omega)) h2_0).2
                  (Nat.not_odd_iff_even.mp ho)
            set g : ℕ → ℕ := fun c =>
              (if c ≤ t then 2 else 0) + (if c = 0 then 2 else 0) + (if c = c₀ then 1 else 0)
            have hle : ∀ c ∈ Finset.range q, g c ≤ (S c).card := by
              intro c hc
              have hclt := Finset.mem_range.mp hc
              dsimp [g]
              by_cases z1 : c = 0
              · rw [z1, if_pos rfl, if_neg (Ne.symm hne0), if_pos (Nat.zero_le t)]; omega
              · by_cases z2 : c = c₀
                · rw [z2, if_neg hne0, if_pos rfl, if_pos hc₀_le, hcard₀]
                · rw [if_neg z1, if_neg z2]
                  by_cases hct : c ≤ t
                  · have := (hS_valid c hclt).1 (h0_le c hct); rw [if_pos hct]; omega
                  · rw [if_neg hct]; exact Nat.zero_le _
            have hgsum : ∑ c ∈ Finset.range q, g c = 2 * t + 5 := by
              dsimp [g]
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hq, hc₀,
                ↓reduceIte]
              have hsub : (Finset.range q).filter (fun c => c ≤ t) = Finset.range (t + 1) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
                Finset.card_range, smul_eq_mul]
              omega
            have := Finset.sum_le_sum hle
            omega
          subst hc₀_zero
          set g : ℕ → ℕ := fun c => (if c ≤ t then 2 else 0) + (if c = 0 then 1 else 0)
          have hle : ∀ c ∈ Finset.range q, g c ≤ (S c).card := by
            intro c hc
            have hclt := Finset.mem_range.mp hc
            dsimp [g]
            by_cases hct : c ≤ t
            · have h2 := (hS_valid c hclt).1 (h0_le c hct)
              rw [if_pos hct]
              by_cases z1 : c = 0 <;> simp only [z1, ↓reduceIte] <;> subst_vars <;> omega
            · rw [if_neg hct]
              by_cases z1 : c = 0 <;> simp only [z1, ↓reduceIte] <;> subst_vars <;> omega
          have hgsum : ∑ c ∈ Finset.range q, g c = 2 * t + 3 := by
            dsimp [g]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hq,
              ↓reduceIte]
            have hsub : (Finset.range q).filter (fun c => c ≤ t) = Finset.range (t + 1) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
              Finset.card_range, smul_eq_mul]
            omega
          have heq_cards := sum_eq_imp_all_eq hle (hsum_card.trans hgsum.symm)
          apply hsame_cosets
          intro c hc r
          have hcc := heq_cards c (Finset.mem_range.mpr hc)
          dsimp [g] at hcc
          rw [coset_mem_opt_iff hq ht hc r, if_pos h1]
          by_cases hc0 : c = 0
          · subst hc0; simp [hSc₀]
          · by_cases hct : c ≤ t
            · simp only [if_pos hct, if_neg hc0, add_zero] at hcc
              simp [hc0, hct, (hS_valid c hc).2.2.2.2.2.2.1 (h0_le c hct) hcc]
            · simp only [if_neg hct, if_neg hc0, add_zero] at hcc
              simp [hc0, hct, Finset.card_eq_zero.mp hcc]
    · by_cases h2 : t ≤ 2 * q - 2
      · set s := t - q
        set k₀ := s + 1
        have hopt_eq : optTriangleIndex q t = k₀ := by
          simp [optTriangleIndex, if_neg h1, if_pos h2, k₀, s]
        have hj_ge : t + 1 ≤ j := by
          by_contra hlt
          exact hjnot (hlead.1 (Finset.mem_range.mpr (by omega)))
        have h0_all : ∀ c < q, (0 : Fin 6) ∈ S c := by
          intro c hc
          rw [hmemS]; dsimp; rw [zero_mul, add_zero]
          exact (hprev c (by omega)).mp (hlead.1 (Finset.mem_range.mpr (by omega)))
        have h1_le : ∀ c ≤ s, (1 : Fin 6) ∈ S c := by
          intro c hc
          rw [hmemS]; dsimp; rw [one_mul]
          exact (hprev (c + q) (by omega)).mp (hlead.1 (Finset.mem_range.mpr (by omega)))
        have hc₀_gt : s < c₀ := by
          by_contra hle
          exact hnot01_c₀ ⟨h0_all c₀ hc₀, h1_le c₀ (by omega)⟩
        set base : ℕ → ℕ := fun c =>
          2 + (if c ≤ s then 2 else 0) + (if c = c₀ then 1 else 0)
        have hbase_le : ∀ c ∈ Finset.range q, base c ≤ (S c).card := by
          intro c hc
          have hclt := Finset.mem_range.mp hc
          dsimp [base]
          by_cases hcs : c ≤ s
          · have h4 := ((hS_valid c hclt).2.2.1 (h0_all c hclt) (h1_le c hcs)).1
            rw [if_pos hcs, if_neg (show c ≠ c₀ by omega)]
            omega
          · have h2c := (hS_valid c hclt).1 (h0_all c hclt)
            rw [if_neg hcs]
            split_ifs with hc0
            · subst hc0; omega
            · omega
        have hbase_sum : ∑ c ∈ Finset.range q, base c = 2 * t + 3 := by
          dsimp [base]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            Finset.sum_ite_eq', Finset.mem_range, hc₀, ↓reduceIte]
          have hsub : (Finset.range q).filter (fun c => c ≤ s) = Finset.range (s + 1) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
          omega
        have heq_base := sum_eq_imp_all_eq hbase_le (hsum_card.trans hbase_sum.symm)
        by_cases hj2q : j < 2 * q
        · set cj := j - q
          have hcj_lt : cj < q := by omega
          have hcj_gt : s < cj := by omega
          have hj1 : (1 : Fin 6) ∈ S cj := by
            rw [hmemS]; dsimp; rw [one_mul, show cj + q = j by omega]; exact hjA
          have h4 := ((hS_valid cj hcj_lt).2.2.1 (h0_all cj hcj_lt) hj1).1
          have hcc := heq_base cj (Finset.mem_range.mpr hcj_lt)
          dsimp [base] at hcc
          rw [if_neg (show ¬ cj ≤ s by omega)] at hcc
          split_ifs at hcc <;> omega
        · by_cases hjk : j < 2 * q + k₀
          · set cj := j - 2 * q
            have hcj_le : cj ≤ s := by omega
            have hcj_lt : cj < q := by omega
            have hj2 : (2 : Fin 6) ∈ S cj := by
              rw [hmemS]; dsimp; rw [show cj + 2 * q = j by omega]; exact hjA
            have h6 := ((hS_valid cj hcj_lt).2.2.2.2.1 (h0_all cj hcj_lt)
              (h1_le cj hcj_le) hj2).2
            have hcc := heq_base cj (Finset.mem_range.mpr hcj_lt)
            dsimp [base] at hcc
            rw [if_pos hcj_le, if_neg (show cj ≠ c₀ by omega)] at hcc
            omega
          · have hk_mem : 2 * q + k₀ ∈ A₀ := by
              rw [hcf]
              have hmem : 2 * q + k₀ ∈
                  ({t - q + 1, t - q + 1 + 2 * q, t - q + 1 + 4 * q} : Finset ℕ) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]; omega
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (by simpa only [optTriangleIndex, if_neg h1, if_pos h2] using hmem))
            have hj_gt : 2 * q + k₀ < j := lt_of_le_of_ne (by omega) (fun h => hjnot (h ▸ hk_mem))
            have hk₀_lt : k₀ < q := by omega
            have h2k : (2 : Fin 6) ∈ S k₀ := by
              rw [hmemS]; dsimp; rw [add_comm]
              exact (hprev (2 * q + k₀) hj_gt).mp hk_mem
            have hc₀_eq : c₀ = k₀ := by
              by_contra hnek
              have hcc := heq_base k₀ (Finset.mem_range.mpr hk₀_lt)
              dsimp [base] at hcc
              rw [if_neg (show ¬ k₀ ≤ s by omega), if_neg (Ne.symm hnek)] at hcc
              have h3 := ((hS_valid k₀ hk₀_lt).2.2.2.1 (h0_all k₀ hk₀_lt) h2k).1
              omega
            subst hc₀_eq
            have hSk₀ : S k₀ = {0, 2, 4} := by
              rcases (hS_valid k₀ hk₀_lt).2.2.2.2.2.1 hodd₀ with h | h
              · exact h
              · exfalso
                have : (0 : Fin 6) ∈ ({1, 3, 5} : Finset (Fin 6)) := h ▸ h0_all k₀ hk₀_lt
                simp at this
            apply hsame_cosets
            intro c hc r
            have hcc := heq_base c (Finset.mem_range.mpr hc)
            dsimp [base] at hcc
            rw [coset_mem_opt_iff hq ht hc r, if_neg h1, if_pos h2]
            by_cases hcs : c ≤ s
            · rw [if_pos hcs, if_neg (show c ≠ k₀ by omega)] at hcc
              have hSc := (hS_valid c hc).2.2.2.2.2.2.2 (h0_all c hc) (h1_le c hcs) (by omega)
              rw [if_pos hcs, hSc]
            · by_cases hck : c = k₀
              · rw [if_neg hcs, if_pos hck, hck, hSk₀]
              · rw [if_neg hcs, if_neg hck] at hcc ⊢
                rw [(hS_valid c hc).2.2.2.2.2.2.1 (h0_all c hc) (by omega)]
      · set s := t - (2 * q - 1)
        have hj_ge : 2 * q - 1 ≤ j := by
          by_contra hlt
          exact hjnot (hlead.1 (Finset.mem_range.mpr (by omega)))
        have h0_all : ∀ c < q, (0 : Fin 6) ∈ S c := by
          intro c hc
          rw [hmemS]; dsimp; rw [zero_mul, add_zero]
          exact (hprev c (by omega)).mp (hlead.1 (Finset.mem_range.mpr (by omega)))
        have h1_lt : ∀ c < q - 1, (1 : Fin 6) ∈ S c := by
          intro c hc
          rw [hmemS]; dsimp; rw [one_mul]
          exact (hprev (c + q) (by omega)).mp (hlead.1 (Finset.mem_range.mpr (by omega)))
        have hc₀_eq : c₀ = q - 1 := by
          by_contra hne
          exact hnot01_c₀ ⟨h0_all c₀ hc₀, h1_lt c₀ (by omega)⟩
        subst hc₀_eq
        have hSq1 : S (q - 1) = {0, 2, 4} := by
          rcases (hS_valid (q - 1) hc₀).2.2.2.2.2.1 hodd₀ with h | h
          · exact h
          · exfalso
            have : (0 : Fin 6) ∈ ({1, 3, 5} : Finset (Fin 6)) := h ▸ h0_all (q - 1) hc₀
            simp at this
        have hj_ne : j ≠ 2 * q - 1 := by
          intro heq
          have h1m : (1 : Fin 6) ∈ S (q - 1) := by
            rw [hmemS]; dsimp; rw [one_mul, show q - 1 + q = j by omega]; exact hjA
          rw [hSq1] at h1m
          simp at h1m
        have h2_mem : ∀ c ≤ s, c + 2 * q ∈ A₀ := by
          intro c hc
          rw [hcf]
          simp only [optTriangleIndex, if_neg h1, if_neg h2, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase, Finset.mem_range, Finset.mem_image]
          left; right; omega
        have hj_gt : 2 * q + s < j := by
          by_contra hle
          have hcs : j - 2 * q ≤ s := by omega
          have hm := h2_mem (j - 2 * q) hcs
          rw [show j - 2 * q + 2 * q = j by omega] at hm
          exact hjnot hm
        have h2_le : ∀ c ≤ s, (2 : Fin 6) ∈ S c := by
          intro c hc
          rw [hmemS]; dsimp
          exact (hprev (c + 2 * q) (by omega)).mp (h2_mem c hc)
        set base : ℕ → ℕ := fun c =>
          if c ≤ s then 6 else if c < q - 1 then 4 else 3
        have hbase_le : ∀ c ∈ Finset.range q, base c ≤ (S c).card := by
          intro c hc
          have hclt := Finset.mem_range.mp hc
          dsimp [base]
          by_cases hcs : c ≤ s
          · rw [if_pos hcs]
            have h6 := ((hS_valid c hclt).2.2.2.2.1 (h0_all c hclt)
              (h1_lt c (by omega)) (h2_le c hcs)).2
            omega
          · rw [if_neg hcs]
            by_cases hcq : c < q - 1
            · rw [if_pos hcq]
              exact ((hS_valid c hclt).2.2.1 (h0_all c hclt) (h1_lt c hcq)).1
            · rw [if_neg hcq, show c = q - 1 by omega, hcard₀]
        have hbase_sum : ∑ c ∈ Finset.range q, base c = 2 * t + 3 := by
          have hform : ∀ c ∈ Finset.range q,
              base c = 4 + (if c ≤ s then 2 else 0) - (if c = q - 1 then 1 else 0) := by
            intro c hc
            have hclt := Finset.mem_range.mp hc
            dsimp [base]
            split_ifs <;> omega
          have hadd : (∑ c ∈ Finset.range q, base c) + 1 = 4 * q + 2 * (s + 1) := by
            have h1 : ∑ c ∈ Finset.range q, (base c + (if c = q - 1 then 1 else 0)) =
                ∑ c ∈ Finset.range q, (4 + (if c ≤ s then 2 else 0)) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have := hform c hc
              have hclt := Finset.mem_range.mp hc
              split_ifs at this ⊢ <;> omega
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hc₀,
              ↓reduceIte, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
            have hsub : (Finset.range q).filter (fun c => c ≤ s) = Finset.range (s + 1) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
            have hite : ∑ x ∈ Finset.range q, (if x ≤ s then 2 else 0) = 2 * (s + 1) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const,
                Finset.card_range, smul_eq_mul]; ring
            rw [hite] at h1
            omega
          omega
        have heq_base := sum_eq_imp_all_eq hbase_le (hsum_card.trans hbase_sum.symm)
        apply hsame_cosets
        intro c hc r
        have hcc := heq_base c (Finset.mem_range.mpr hc)
        dsimp [base] at hcc
        rw [coset_mem_opt_iff hq ht hc r, if_neg h1, if_neg h2]
        by_cases hcs : c ≤ s
        · rw [if_pos hcs, ((hS_valid c hc).2.2.2.2.1 (h0_all c hc) (h1_lt c (by omega))
            (h2_le c hcs)).1]
          simp
        · rw [if_neg hcs] at hcc ⊢
          by_cases hcq : c < q - 1
          · rw [if_pos hcq] at hcc ⊢
            rw [(hS_valid c hc).2.2.2.2.2.2.2 (h0_all c hc) (h1_lt c hcq) hcc]
          · rw [if_neg hcq, show c = q - 1 by omega, hSq1]
  exact ⟨⟨hfeas, hmax⟩, fun A hA hle => indLexLe_antisymm hA.1 hfeas.1 (hmax A hA) hle⟩

/-- Complete `3`-smooth positive resolution of MathOverflow 504554: for every `n = 2^a * 3^b` with
`a ≥ 1` and `b ≥ 1`, and every `m ∈ {2, ..., n - 2}` (both even and odd), the conjectured set
`A*(n, m)` is the unique lexicographically maximal feasible subset. -/
theorem threeSmooth_unique_lexMax {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm2 : 2 ≤ m) (hmn : m ≤ 2 ^ a * 3 ^ b - 2) :
    let n := 2 ^ a * 3 ^ b
    (Even m → IsLexMax n m (evenCandidate n m) ∧
      ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n (evenCandidate n m) A →
        A = evenCandidate n m) ∧
    (Odd m →
      (∀ k < n / 3,
        (∀ k' < n / 3, IndLexLe n (oddCandidate n m k') (oddCandidate n m k)) →
        IsLexMax n m (oddCandidate n m k) ∧
          ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n (oddCandidate n m k) A →
            A = oddCandidate n m k)) := by
  intro n
  set u := a - 1
  set v := b - 1
  set q := 2 ^ u * 3 ^ v
  have hq : 0 < q := by positivity
  have hn_eq : n = 6 * q := by
    dsimp [n, q]
    have ha' : a = u + 1 := by omega
    have hb' : b = v + 1 := by omega
    rw [ha', hb', pow_succ, pow_succ]
    ring
  refine ⟨?_, ?_⟩
  · intro hme
    exact evenCandidate_unique_lexMax (by omega) ⟨3 * q, by omega⟩ hm2 hmn hme
  · intro hmo k hk hkmax
    rcases hmo with ⟨w, hw⟩
    have hm3 : 3 ≤ m := by omega
    set t := w - 1
    have hmt : m = 2 * t + 3 := by omega
    have ht : t ≤ 3 * q - 3 := by omega
    have hkeq : k = optTriangleIndex q t := by
      by_contra hne
      have hlt := oddCandidate_unique_best_k hq ht (by omega) hne
      have hk0_lt : optTriangleIndex q t < n / 3 := by
        dsimp [optTriangleIndex]; split_ifs <;> omega
      have hle := hkmax (optTriangleIndex q t) hk0_lt
      rw [hn_eq, hmt] at hle
      exact ((indLexLe_not_iff_indLexLt (6 * q) _ _).mpr hlt) hle
    rw [hn_eq, hmt, hkeq]
    exact threeSmooth_odd_unique_lexMax u v ht

/-! ## Section 5: Radical decimation, Lam-Leung fiber decomposition, and the complete `ω(n) ≤ 4`
dichotomy -/

/-- Radical prime-power decimation: when `n = d * n₀` (`n₀, d ≥ 1`) has the same prime factors as
`n₀`, a subset `B ⊆ range (d * n₀)` has vanishing root sum if and only if each residue fiber
`{j < n₀ | j * d + r ∈ B}` (`0 ≤ r < d`) has vanishing `n₀`-th root sum. -/
theorem vanishing_iff_decimated_fibers {n₀ d : ℕ} (hn₀ : 0 < n₀) (hd : 0 < d)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ n₀) {B : Finset ℕ}
    (hB : B ⊆ Finset.range (d * n₀)) :
    (∑ k ∈ B, zeta (d * n₀) k = 0) ↔
      ∀ r < d, ∑ j ∈ (Finset.range n₀).filter (fun j => j * d + r ∈ B), zeta n₀ j = 0 := by
  set fiber : ℕ → Finset ℕ := fun r => (Finset.range n₀).filter (fun j => j * d + r ∈ B)
  have hzeta_d : zeta (d * n₀) d = zeta n₀ 1 := by
    simpa using zeta_mul_cancel (n := n₀) (k := 1) hd
  have hsplit : ∑ k ∈ B, zeta (d * n₀) k =
      ∑ r ∈ Finset.range d, zeta (d * n₀) r * ∑ j ∈ fiber r, zeta n₀ j := by
    have hbij : (Finset.range d).biUnion (fun r => (fiber r).image (fun j => j * d + r)) = B := by
      ext k
      simp only [fiber, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨r, _, j, ⟨_, hkB⟩, rfl⟩
        exact hkB
      · intro hkB
        have hklt := Finset.mem_range.mp (hB hkB)
        refine ⟨k % d, Nat.mod_lt k hd, k / d,
          ⟨Nat.div_lt_of_lt_mul (by linarith), ?_⟩, ?_⟩
        · rwa [mul_comm (k / d) d, Nat.div_add_mod]
        · rw [mul_comm (k / d) d, Nat.div_add_mod]
    conv_lhs => rw [← hbij]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right hd (by omega)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm, zeta_add, mul_comm j d, zeta_mul_cancel hd]
    · intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨j₂, _, heq⟩
      have h1 := Finset.mem_range.mp hr₁
      have h2 := Finset.mem_range.mp hr₂
      have := congrArg (· % d) heq
      simp only [add_comm (_ * d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2] at this
      exact hne this.symm
  constructor
  · intro hsum
    set Fr : ℕ → Polynomial ℚ := fun r => ∑ j ∈ fiber r, Polynomial.X ^ j
    set P : Polynomial ℚ :=
      ∑ r ∈ Finset.range d, Polynomial.X ^ r * Polynomial.expand ℚ d (Fr r)
    have hP_eval : Polynomial.aeval (zeta (d * n₀) 1) P = 0 := by
      dsimp [P, Fr]
      simp only [map_sum, map_mul, map_pow, Polynomial.expand_X, Polynomial.aeval_X]
      rw [← hsum, hsplit]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← zeta_eq_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zeta_eq_pow (d * n₀) d, hzeta_d, ← zeta_eq_pow]
    have hdvd : Polynomial.expand ℚ d (Polynomial.cyclotomic n₀ ℚ) ∣ P := by
      rw [← cyclotomic_radical_expand hd hprimes]
      exact rat_poly_dvd_cyclotomic_of_zeta_root (by positivity) hP_eval
    rcases hdvd with ⟨Q, hPQ⟩
    set Φ₀ := Polynomial.cyclotomic n₀ ℚ
    have hcoeff_P : ∀ r < d, ∀ j : ℕ, P.coeff (j * d + r) = (Fr r).coeff j := by
      intro r hr j
      dsimp [P]
      simp only [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single r]
      · rw [Polynomial.coeff_X_pow_mul, mul_comm j d, Polynomial.coeff_expand_mul' hd]
      · intro s hs hsr
        have hslt := Finset.mem_range.mp hs
        by_cases hle : s ≤ j * d + r
        · have hsub : j * d + r = (j * d + r - s) + s := by omega
          rw [hsub, Polynomial.coeff_X_pow_mul, Polynomial.coeff_expand hd]
          have hndvd : ¬ d ∣ j * d + r - s := by
            intro ⟨w, hw⟩
            have : (j * d + r) % d = (s + d * w) % d := congrArg (· % d) (by omega)
            simp only [add_comm (j * d), Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hslt] at this
            exact hsr this.symm
          exact if_neg hndvd
        · rw [Polynomial.coeff_X_pow_mul']
          simp [hle]
      · intro habs
        exact False.elim (habs (Finset.mem_range.mpr hr))
    intro r hr
    set Qr : Polynomial ℚ :=
      ∑ m ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff (m * d + r)) * Polynomial.X ^ m
    have hFr_eq : Fr r = Φ₀ * Qr := by
      ext j
      rw [← hcoeff_P r hr j, hPQ, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hQr_coeff : ∀ m : ℕ, Qr.coeff m = Q.coeff (m * d + r) := by
        intro m
        dsimp [Qr]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
        split_ifs with hlt
        · rfl
        · symm
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have : Q.natDegree + 1 ≤ m := by omega
          nlinarith
      symm
      calc ∑ p ∈ Finset.antidiagonal j, Φ₀.coeff p.1 * Qr.coeff p.2
          = ∑ p ∈ Finset.antidiagonal j,
              (Polynomial.expand ℚ d Φ₀).coeff (p.1 * d) * Q.coeff (p.2 * d + r) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hQr_coeff, mul_comm p.1 d, Polynomial.coeff_expand_mul' hd]
        _ = ∑ uv ∈ (Finset.antidiagonal (j * d + r)).filter (fun uv => uv.1 % d = 0),
              (Polynomial.expand ℚ d Φ₀).coeff uv.1 * Q.coeff uv.2 := by
            refine Finset.sum_bij (fun p _ => (p.1 * d, p.2 * d + r)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro p hp
              have h := Finset.mem_antidiagonal.mp hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by nlinarith),
                Nat.mul_mod_left p.1 d⟩
            · intro p₁ _ p₂ _ heq
              have h1 : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.fst heq)
              have h2 : p₁.2 = p₂.2 := by
                have := congrArg Prod.snd heq
                exact Nat.eq_of_mul_eq_mul_right hd (by dsimp at this; omega)
              exact Prod.ext h1 h2
            · intro uv huv
              rcases Finset.mem_filter.mp huv with ⟨hanti, hmod⟩
              have h := Finset.mem_antidiagonal.mp hanti
              have hu : uv.1 = (uv.1 / d) * d := by
                have hud := Nat.div_add_mod uv.1 d
                rw [hmod, add_zero, mul_comm] at hud
                exact hud.symm
              have hu' : uv.1 = (uv.1 / d) * d := hu
              have hle : r ≤ uv.2 := by
                by_contra hlt
                have h1 : (uv.1 + uv.2) % d = uv.2 := by
                  rw [hu', add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                have h2 : (j * d + r) % d = r := by
                  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
                rw [h, h2] at h1
                omega
              have hv_mod : (uv.2 - r) % d = 0 := by
                have h1 : uv.1 + (uv.2 - r) = j * d := by omega
                have h2 := congrArg (· % d) h1
                rw [hu', add_comm, Nat.add_mul_mod_self_right, Nat.mul_mod_left] at h2
                exact h2
              have hv : uv.2 = ((uv.2 - r) / d) * d + r := by
                have hvd : uv.2 - r = d * ((uv.2 - r) / d) := by
                  have := Nat.div_add_mod (uv.2 - r) d
                  rw [hv_mod, add_zero] at this
                  exact this.symm
                rw [mul_comm] at hvd
                omega
              refine ⟨(uv.1 / d, (uv.2 - r) / d), ?_, Prod.ext hu.symm hv.symm⟩
              rw [Finset.mem_antidiagonal]
              exact Nat.eq_of_mul_eq_mul_right hd (by nlinarith)
        _ = ∑ uv ∈ Finset.antidiagonal (j * d + r),
              (Polynomial.expand ℚ d Φ₀).coeff uv.1 * Q.coeff uv.2 := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun uv huv hnot => ?_
            have hndvd : ¬ d ∣ uv.1 := fun h =>
              hnot (Finset.mem_filter.mpr ⟨huv, Nat.mod_eq_zero_of_dvd h⟩)
            rw [Polynomial.coeff_expand hd, if_neg hndvd, zero_mul]
    have hΦ₀_eval : Polynomial.aeval (zeta n₀ 1) Φ₀ = 0 := by
      dsimp [Φ₀]
      rw [Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_zeta hn₀) hn₀]
      exact minpoly.aeval ℚ (zeta n₀ 1)
    have hev := congrArg (Polynomial.aeval (zeta n₀ 1)) hFr_eq
    rw [map_mul, hΦ₀_eval, zero_mul] at hev
    dsimp [Fr] at hev
    simp only [map_sum, map_pow, Polynomial.aeval_X, ← zeta_eq_pow] at hev
    exact hev
  · intro hfib
    rw [hsplit]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [hfib r (Finset.mem_range.mp hr), mul_zero]

private lemma odd_span_decimate {n₀ d : ℕ} (hn₀ : 0 < n₀) (hd : 0 < d)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ n₀) {B : Finset ℕ}
    (hsub : B ⊆ Finset.range (d * n₀)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (d * n₀) k = 0) :
    ∃ B₀ : Finset ℕ, ∃ hB₀ : B₀.Nonempty,
      B₀ ⊆ Finset.range n₀ ∧ Odd B₀.card ∧ (∑ j ∈ B₀, zeta n₀ j = 0) ∧
      d * (B₀.max' hB₀ - B₀.min' hB₀) ≤ B.max' hB - B.min' hB := by
  set fiber : ℕ → Finset ℕ := fun r => (Finset.range n₀).filter (fun j => j * d + r ∈ B)
  have hfib_zero := (vanishing_iff_decimated_fibers hn₀ hd hprimes hsub).mp hsum
  have hcard : ∑ r ∈ Finset.range d, (fiber r).card = B.card := by
    have hbij : (Finset.range d).biUnion (fun r => (fiber r).image (fun j => j * d + r)) = B := by
      ext k
      simp only [fiber, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
      refine ⟨by rintro ⟨r, _, j, ⟨_, hkB⟩, rfl⟩; exact hkB, fun hkB => ?_⟩
      have hklt := Finset.mem_range.mp (hsub hkB)
      refine ⟨k % d, Nat.mod_lt k hd, k / d, ⟨Nat.div_lt_of_lt_mul (by linarith), ?_⟩, ?_⟩
      · rwa [mul_comm (k / d) d, Nat.div_add_mod]
      · rw [mul_comm (k / d) d, Nat.div_add_mod]
    conv_rhs => rw [← hbij]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun r _ =>
        (Finset.card_image_of_injective _ fun j₁ j₂ h =>
          Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h)).symm
    · intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨j₂, _, heq⟩
      have h1 := Finset.mem_range.mp hr₁
      have h2 := Finset.mem_range.mp hr₂
      have := congrArg (· % d) heq
      simp only [add_comm (_ * d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2] at this
      exact hne this.symm
  obtain ⟨r, hr, hoddr⟩ : ∃ r < d, Odd (fiber r).card := by
    by_contra hall
    have hev : Even (∑ r ∈ Finset.range d, (fiber r).card) :=
      Finset.even_sum _ fun r hr =>
        Nat.not_odd_iff_even.mp fun ho => hall ⟨r, Finset.mem_range.mp hr, ho⟩
    rw [hcard] at hev
    rcases hev with ⟨w₁, hw₁⟩
    rcases hodd with ⟨w₂, hw₂⟩
    omega
  have hne_r : (fiber r).Nonempty := by
    rcases hoddr with ⟨w, hw⟩
    exact Finset.card_pos.mp (by omega)
  refine ⟨fiber r, hne_r, Finset.filter_subset _ _, hoddr, hfib_zero r hr, ?_⟩
  have hmax_mem : (fiber r).max' hne_r * d + r ∈ B :=
    (Finset.mem_filter.mp (Finset.max'_mem (fiber r) hne_r)).2
  have hmin_mem : (fiber r).min' hne_r * d + r ∈ B :=
    (Finset.mem_filter.mp (Finset.min'_mem (fiber r) hne_r)).2
  set mx := (fiber r).max' hne_r
  set mn := (fiber r).min' hne_r
  have h1 : mx * d + r ≤ B.max' hB := Finset.le_max' B _ hmax_mem
  have h2 : B.min' hB ≤ mn * d + r := Finset.min'_le B _ hmin_mem
  have h3 : mn ≤ mx := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have h4 : d * mn ≤ d * mx := Nat.mul_le_mul_left d h3
  rw [Nat.mul_sub_left_distrib]
  rw [mul_comm mx d] at h1
  rw [mul_comm mn d] at h2
  omega

private lemma antipodal_signed_reduction {M L : ℕ} (hM : 3 ≤ M) (_hModd : Odd M) (hL : L < M)
    {B : Finset ℕ} (_hsub : B ⊆ Finset.range (2 * M)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (2 * M) k = 0) (hspan : B.max' hB - B.min' hB ≤ M + L) :
    ∃ f : ℕ → ℤ,
      (∑ k ∈ Finset.range M, (f k : ℂ) * zeta (2 * M) k = 0) ∧
      (∀ k < M, L < k → f k = 0 ∨ f k = 1) ∧
      (∃ k < M, f k ≠ 0) := by
  set a := B.min' hB
  set B' : Finset ℕ := B.image (fun k => k - a)
  have hB'sub : B' ⊆ Finset.range (M + L + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have h1 := Finset.min'_le B k hk
    have h2 := Finset.le_max' B k hk
    exact Finset.mem_range.mpr (by omega)
  have hB'2M : B' ⊆ Finset.range (2 * M) :=
    hB'sub.trans (Finset.range_mono (by omega))
  have hinj : Set.InjOn (fun k => k - a) (B : Set ℕ) := by
    intro x hx y hy h
    dsimp at h
    have h1 : a ≤ x := Finset.min'_le B x hx
    have h2 : a ≤ y := Finset.min'_le B y hy
    omega
  have hB'card : B'.card = B.card := Finset.card_image_of_injOn hinj
  have hB'sum : ∑ x ∈ B', zeta (2 * M) x = 0 := by
    rw [Finset.sum_image hinj]
    have h1 : zeta (2 * M) a * ∑ k ∈ B, zeta (2 * M) (k - a) = 0 := by
      rw [Finset.mul_sum]
      have h2 : ∑ k ∈ B, zeta (2 * M) a * zeta (2 * M) (k - a) = ∑ k ∈ B, zeta (2 * M) k :=
        Finset.sum_congr rfl fun k hk => by
          rw [← zeta_add, Nat.add_sub_of_le (Finset.min'_le B k hk)]
      rw [h2, hsum]
    exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
  set f : ℕ → ℤ := fun k =>
    (if k ∈ B' then 1 else 0) - (if k + M ∈ B' then 1 else 0)
  refine ⟨f, ?_, ?_, ?_⟩
  · have hpair : ∀ k : ℕ, (f k : ℂ) * zeta (2 * M) k =
        (if k ∈ B' then zeta (2 * M) k else 0) +
        (if k + M ∈ B' then zeta (2 * M) (k + M) else 0) := by
      intro k
      dsimp [f]
      rw [zeta_add_half (by omega)]
      split_ifs <;> simp
    simp_rw [hpair, Finset.sum_add_distrib]
    have hshift : ∑ k ∈ Finset.range M, (if k + M ∈ B' then zeta (2 * M) (k + M) else 0) =
        ∑ k ∈ Finset.Ico M (2 * M), (if k ∈ B' then zeta (2 * M) k else 0) := by
      refine Finset.sum_bij (fun k _ => k + M) ?_ (fun _ _ _ _ h => by omega) ?_ (fun _ _ => rfl)
      · intro k hk
        have h := Finset.mem_range.mp hk
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj
        have h := Finset.mem_Ico.mp hj
        exact ⟨j - M, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hshift]
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hunion : Finset.range M ∪ Finset.Ico M (2 * M) = Finset.range (2 * M) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB'2M, hB'sum]
  · intro k hk hLk
    have hnot : k + M ∉ B' := by
      intro hm
      have h := Finset.mem_range.mp (hB'sub hm)
      omega
    dsimp [f]
    rw [if_neg hnot, sub_zero]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · by_contra hall
    have hfz : ∀ k ∈ Finset.range M, f k = 0 := by
      intro k hk
      by_contra hne
      exact hall ⟨k, Finset.mem_range.mp hk, hne⟩
    have hsumf : ∑ k ∈ Finset.range M, f k = 0 := Finset.sum_eq_zero hfz
    have hdiff : ∑ k ∈ Finset.range M, f k =
        ((B'.card : ℤ) - 2 * ((Finset.range M).filter (fun k => k + M ∈ B')).card) := by
      dsimp [f]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ k ∈ Finset.range M, (if k ∈ B' then (1 : ℤ) else 0) =
          (((Finset.range M).filter (fun k => k ∈ B')).card : ℤ) := by
        rw [Finset.sum_boole]
      have h2 : ∑ k ∈ Finset.range M, (if k + M ∈ B' then (1 : ℤ) else 0) =
          (((Finset.range M).filter (fun k => k + M ∈ B')).card : ℤ) := by simp
      have h3 : B'.card = ((Finset.range M).filter (fun k => k ∈ B')).card +
          ((Finset.range M).filter (fun k => k + M ∈ B')).card := by
        have hpart : B' = (B'.filter (fun k => k < M)) ∪ (B'.filter (fun k => M ≤ k)) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · intro hx
            exact if h : x < M then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, by omega⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hd : Disjoint (B'.filter (fun k => k < M)) (B'.filter (fun k => M ≤ k)) := by
          rw [Finset.disjoint_left]; intro x h1' h2'
          simp only [Finset.mem_filter] at h1' h2'; omega
        conv_lhs => rw [hpart]
        rw [Finset.card_union_of_disjoint hd]
        congr 1
        · have heq_s : B'.filter (fun k => k < M) =
              (Finset.range M).filter (fun k => k ∈ B') := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_range]
            exact and_comm
          rw [heq_s]
        · refine Finset.card_bij (fun x _ => x - M) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxB, hxM⟩
            have hlt := Finset.mem_range.mp (hB'2M hxB)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by rwa [Nat.sub_add_cancel hxM]⟩
          · intro x₁ hx₁ x₂ hx₂ h
            have g1 := (Finset.mem_filter.mp hx₁).2
            have g2 := (Finset.mem_filter.mp hx₂).2
            omega
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkr, hkB⟩
            exact ⟨k + M, Finset.mem_filter.mpr ⟨hkB, by omega⟩, by omega⟩
      rw [h1, h2, h3]
      push_cast
      ring
    rw [hsumf, hB'card] at hdiff
    rcases hodd with ⟨w, hw⟩
    rw [hw] at hdiff
    push_cast at hdiff
    omega

private lemma signed_sum_to_odd_root {M : ℕ} (hM : 1 ≤ M) (hModd : Odd M) {f : ℕ → ℤ}
    (hsum : ∑ k ∈ Finset.range M, (f k : ℂ) * zeta (2 * M) k = 0) :
    let ω : ℂ := -zeta (2 * M) 1
    IsPrimitiveRoot ω M ∧
      ∑ k ∈ Finset.range M, (((-1 : ℤ) ^ k * f k : ℤ) : ℂ) * ω ^ k = 0 := by
  intro ω
  refine ⟨?_, ?_⟩
  · refine (IsPrimitiveRoot.iff_def ω M).mpr ⟨?_, ?_⟩
    · dsimp [ω]
      rw [neg_eq_neg_one_mul, mul_pow, hModd.neg_one_pow, ← zeta_eq_pow, zeta_half hM]
      ring
    · intro l hl
      dsimp [ω] at hl
      have h2l : zeta (2 * M) 1 ^ (2 * l) = 1 := by
        have hsq : (-zeta (2 * M) 1) ^ (2 * l) = 1 := by
          rw [mul_comm 2 l, pow_mul, hl, one_pow]
        rw [neg_eq_neg_one_mul, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul] at hsq
        exact hsq
      have hdvd2 : 2 * M ∣ 2 * l := (isPrimitiveRoot_zeta (by omega)).dvd_of_pow_eq_one (2 * l) h2l
      have hdvdM : M ∣ l := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hdvd2
      exact hdvdM
  · rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [ω]
    push_cast
    rw [neg_eq_neg_one_mul (zeta (2 * M) 1), mul_pow, ← zeta_eq_pow]
    have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℂ) ^ k * (f k : ℂ) * ((-1 : ℂ) ^ k * zeta (2 * M) k)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((f k : ℂ) * zeta (2 * M) k) := by ring
      _ = (f k : ℂ) * zeta (2 * M) k := by rw [h1, one_mul]

private lemma rat_linIndep_of_spans_powers {M : ℕ} (hM : 0 < M) {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = Nat.totient M) (e : ι → ℂ)
    (hspan : ∀ k < M, ω ^ k ∈ Submodule.span ℚ (Set.range e)) :
    LinearIndependent ℚ e := by
  set N := Nat.totient M
  have hN_le : N ≤ M := Nat.totient_le M
  have hpow_ind : LinearIndependent ℚ (fun r : Fin N => ω ^ r.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    set P : Polynomial ℚ := ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.val
    have hPeval : Polynomial.aeval ω P = 0 := by
      dsimp [P]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simpa [Algebra.smul_def] using hc
    have hdvd : Polynomial.cyclotomic M ℚ ∣ P := by
      rw [Polynomial.cyclotomic_eq_minpoly_rat hω hM]
      exact minpoly.dvd ℚ ω hPeval
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.natDegree < N := by
        refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
        dsimp [P]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        have hNpos : 0 < N := Nat.totient_pos.mpr hM
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr ?_
        intro i _
        exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_cyclotomic] at hle
      omega
    have hcoeff : P.coeff r.val = c r := by
      dsimp [P]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr
        have hne_val : r.val ≠ b.val := fun h => hbr (Fin.ext h).symm
        rw [if_neg hne_val]
      · intro habs
        exact False.elim (habs (Finset.mem_univ r))
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  have hsub : Submodule.span ℚ (Set.range (fun r : Fin N => ω ^ r.val)) ≤
      Submodule.span ℚ (Set.range e) := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hspan r.val (lt_of_lt_of_le r.isLt hN_le)
  have hfin : FiniteDimensional ℚ (Submodule.span ℚ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range e)
  have hfr_ge : N ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range e)) := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun r : Fin N => ω ^ r.val))) = N := by
      rw [finrank_span_eq_card hpow_ind, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono hsub
  have hfr_le : Module.finrank ℚ (Submodule.span ℚ (Set.range e)) ≤ Fintype.card ι :=
    finrank_range_le_card e
  have hfr_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range e)) = Fintype.card ι := by omega
  set φ : (ι → ℚ) →ₗ[ℚ] ℂ := Fintype.linearCombination ℚ e
  have hrange : LinearMap.range φ = Submodule.span ℚ (Set.range e) :=
    Fintype.range_linearCombination ℚ e
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hfr_eq, Module.finrank_fintype_fun_eq_card] at hrn
  have hker0 : Module.finrank ℚ (LinearMap.ker φ) = 0 := by omega
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have hφc : φ c = φ 0 := by
    rw [map_zero]
    simpa [φ, Fintype.linearCombination_apply] using hc
  exact congrFun (hinj hφc)

private lemma crt_root_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (a * b)) :
    ∃ ξ₁ ξ₂ : ℂ, IsPrimitiveRoot ξ₁ a ∧ IsPrimitiveRoot ξ₂ b ∧
      ∀ k : ℕ, ω ^ k = ξ₁ ^ (k % a) * ξ₂ ^ (k % b) := by
  set u := Nat.chineseRemainder hcop 1 0
  set v := Nat.chineseRemainder hcop 0 1
  have hu_a : u.val % a = 1 % a := u.prop.1
  have hu_b : u.val % b = 0 := by simpa [Nat.ModEq] using u.prop.2
  have hv_a : v.val % a = 0 := by simpa [Nat.ModEq] using v.prop.1
  have hv_b : v.val % b = 1 % b := v.prop.2
  rcases Nat.dvd_of_mod_eq_zero hu_b with ⟨s, hs⟩
  rcases Nat.dvd_of_mod_eq_zero hv_a with ⟨t, ht⟩
  set ξ₁ : ℂ := ω ^ u.val
  set ξ₂ : ℂ := ω ^ v.val
  have hξ₁_pow : ξ₁ ^ a = 1 := by
    dsimp [ξ₁]
    rw [← pow_mul, hs, mul_right_comm, mul_comm b a, pow_mul, hω.pow_eq_one, one_pow]
  have hξ₂_pow : ξ₂ ^ b = 1 := by
    dsimp [ξ₂]
    rw [← pow_mul, ht, mul_right_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hsum_mod : (u.val + v.val) % (a * b) = 1 % (a * b) := by
    have hma : (u.val + v.val) ≡ 1 [MOD a] := by
      have h1 : u.val ≡ 1 [MOD a] := hu_a
      have h2 : v.val ≡ 0 [MOD a] := by simp [Nat.ModEq, hv_a]
      simpa using h1.add h2
    have hmb : (u.val + v.val) ≡ 1 [MOD b] := by
      have h1 : u.val ≡ 0 [MOD b] := by simp [Nat.ModEq, hu_b]
      have h2 : v.val ≡ 1 [MOD b] := hv_b
      simpa using h1.add h2
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
  have hprod : ∀ k : ℕ, ω ^ k = ξ₁ ^ (k % a) * ξ₂ ^ (k % b) := by
    intro k
    have h1 : ξ₁ ^ k = ξ₁ ^ (k % a) := by
      conv_lhs => rw [← Nat.div_add_mod k a, pow_add, pow_mul, hξ₁_pow, one_pow, one_mul]
    have h2 : ξ₂ ^ k = ξ₂ ^ (k % b) := by
      conv_lhs => rw [← Nat.div_add_mod k b, pow_add, pow_mul, hξ₂_pow, one_pow, one_mul]
    rw [← h1, ← h2]
    dsimp [ξ₁, ξ₂]
    rw [← mul_pow, ← pow_add]
    have hbase : ω ^ (u.val + v.val) = ω := by
      rw [← Nat.div_add_mod (u.val + v.val) (a * b), pow_add, pow_mul, hω.pow_eq_one, one_pow,
        one_mul, hsum_mod]
      by_cases hab1 : a * b = 1
      · rw [hab1, Nat.mod_one, pow_zero]
        have h1 := hω.pow_eq_one
        rw [hab1, pow_one] at h1
        exact h1.symm
      · have hab_pos : 0 < a * b := Nat.mul_pos ha hb
        rw [Nat.mod_eq_of_lt (by omega), pow_one]
    rw [hbase]
  refine ⟨ξ₁, ξ₂, ?_, ?_, hprod⟩
  · refine (IsPrimitiveRoot.iff_def ξ₁ a).mpr ⟨hξ₁_pow, fun l hl => ?_⟩
    have hlb : ω ^ (l * b) = 1 := by
      rw [hprod (l * b), Nat.mul_mod_left, pow_zero, mul_one]
      have : ξ₁ ^ (l * b % a) = ξ₁ ^ (l * b) := by
        conv_rhs => rw [← Nat.div_add_mod (l * b) a, pow_add, pow_mul, hξ₁_pow, one_pow, one_mul]
      rw [this, pow_mul, hl, one_pow]
    have hdvd : a * b ∣ l * b := hω.dvd_of_pow_eq_one _ hlb
    exact (mul_dvd_mul_iff_right (Nat.ne_of_gt hb)).mp hdvd
  · refine (IsPrimitiveRoot.iff_def ξ₂ b).mpr ⟨hξ₂_pow, fun l hl => ?_⟩
    have hla : ω ^ (l * a) = 1 := by
      rw [hprod (l * a), Nat.mul_mod_left, pow_zero, one_mul]
      have : ξ₂ ^ (l * a % b) = ξ₂ ^ (l * a) := by
        conv_rhs => rw [← Nat.div_add_mod (l * a) b, pow_add, pow_mul, hξ₂_pow, one_pow, one_mul]
      rw [this, pow_mul, hl, one_pow]
    have hdvd : a * b ∣ l * a := hω.dvd_of_pow_eq_one _ hla
    rw [mul_comm a b] at hdvd
    exact (mul_dvd_mul_iff_right (Nat.ne_of_gt ha)).mp hdvd

private lemma prim_pow_sum_eq_zero {p : ℕ} (hp : 2 ≤ p) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ p) :
    ∑ i ∈ Finset.range p, ξ ^ i = 0 :=
  hξ.geom_sum_eq_zero (by omega)

private lemma prim_last_pow_eq_neg_sum {p : ℕ} (hp : 2 ≤ p) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ p) :
    ξ ^ (p - 1) = -∑ i ∈ Finset.range (p - 1), ξ ^ i := by
  have h := prim_pow_sum_eq_zero hp hξ
  have hp1 : p = (p - 1) + 1 := by omega
  conv at h => lhs; rw [hp1]
  rw [Finset.sum_range_succ] at h
  linear_combination h

/-- Self-contained Lam-Leung signed CRT-fiber decomposition for `n = 6 * p` (`p ≥ 5` prime): if
`∑_{k < 3*p} f(k) * zeta (6*p) k = 0` with `f(k) ∈ ℤ`, then `(-1)^k * f(k) = u(k % 3) + v(k % p)`
for integer functions `u, v : ℕ → ℤ`. -/
theorem lam_leung_signed_two_primes {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) {f : ℕ → ℤ}
    (hsum : ∑ k ∈ Finset.range (3 * p), (f k : ℂ) * zeta (6 * p) k = 0) :
    ∃ u v : ℕ → ℤ, ∀ k < 3 * p, (-1 : ℤ) ^ k * f k = u (k % 3) + v (k % p) := by
  have hModd : Odd (3 * p) :=
    Odd.mul ⟨1, by ring⟩ (hp.odd_of_ne_two (by omega))
  have h6p : 6 * p = 2 * (3 * p) := by ring
  rw [h6p] at hsum
  rcases signed_sum_to_odd_root (by omega) hModd hsum with ⟨hω, hωsum⟩
  set ω : ℂ := -zeta (2 * (3 * p)) 1
  have hcop : Nat.Coprime 3 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
  rcases crt_root_split (by norm_num) hp.pos hcop hω with ⟨ξ₁, ξ₂, hξ₁, hξ₂, hsplit⟩
  set idx : ℕ → ℕ → ℕ := fun i j => (Nat.chineseRemainder hcop i j).val
  have hidx_lt : ∀ i < 3, ∀ j < p, idx i j < 3 * p := fun i _ j _ =>
    Nat.chineseRemainder hcop i j |>.val |> fun _ =>
      (Nat.chineseRemainder_lt_mul hcop i j (by norm_num) (Nat.ne_of_gt hp.pos))
  have hidx_mod1 : ∀ i < 3, ∀ j < p, idx i j % 3 = i := fun i hi j _ => by
    have h := (Nat.chineseRemainder hcop i j).prop.1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using h
  have hidx_mod2 : ∀ i < 3, ∀ j < p, idx i j % p = j := fun i _ j hj => by
    have h := (Nat.chineseRemainder hcop i j).prop.2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hj] using h
  set S : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * f k
  set g : ℕ → ℕ → ℤ := fun i j => S (idx i j)
  set u : ℕ → ℤ := fun i => g i (p - 1)
  set v : ℕ → ℤ := fun j => g 2 j - u 2
  set T : ℕ → ℕ → ℤ := fun i j => g i j - u i - v j
  have hgrid : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p,
      (g i j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) = 0 := by
    rw [← hωsum, ← Finset.sum_product']
    refine Finset.sum_bij (fun ij _ => idx ij.1 ij.2) ?_ ?_ ?_ ?_
    · intro ij hij
      rcases Finset.mem_product.mp hij with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (hidx_lt ij.1 (Finset.mem_range.mp h1)
        ij.2 (Finset.mem_range.mp h2))
    · intro ij₁ h₁ ij₂ h₂ heq
      rcases Finset.mem_product.mp h₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp h₂ with ⟨h2a, h2b⟩
      have e1 : ij₁.1 = ij₂.1 := by
        rw [← hidx_mod1 ij₁.1 (Finset.mem_range.mp h1a) ij₁.2 (Finset.mem_range.mp h1b),
          ← hidx_mod1 ij₂.1 (Finset.mem_range.mp h2a) ij₂.2 (Finset.mem_range.mp h2b), heq]
      have e2 : ij₁.2 = ij₂.2 := by
        rw [← hidx_mod2 ij₁.1 (Finset.mem_range.mp h1a) ij₁.2 (Finset.mem_range.mp h1b),
          ← hidx_mod2 ij₂.1 (Finset.mem_range.mp h2a) ij₂.2 (Finset.mem_range.mp h2b), heq]
      exact Prod.ext e1 e2
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      have hm1 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      have hm2 : k % p < p := Nat.mod_lt k hp.pos
      refine ⟨(k % 3, k % p),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm1, Finset.mem_range.mpr hm2⟩, ?_⟩
      have hme : idx (k % 3) (k % p) ≡ k [MOD 3 * p] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨hidx_mod1 _ hm1 _ hm2, hidx_mod2 _ hm1 _ hm2⟩
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (hidx_lt _ hm1 _ hm2), Nat.mod_eq_of_lt hklt] at hme
    · intro ij hij
      rcases Finset.mem_product.mp hij with ⟨h1, h2⟩
      have hi := Finset.mem_range.mp h1
      have hj := Finset.mem_range.mp h2
      dsimp [g, S]
      rw [hsplit, hidx_mod1 _ hi _ hj, hidx_mod2 _ hi _ hj]
  have hTsum : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p,
      (T i j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) = 0 := by
    have hz1 : ∑ i ∈ Finset.range 3, ξ₁ ^ i = 0 := prim_pow_sum_eq_zero (by norm_num) hξ₁
    have hz2 : ∑ j ∈ Finset.range p, ξ₂ ^ j = 0 := prim_pow_sum_eq_zero (by omega) hξ₂
    have hu_z : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p,
        (u i : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ j ∈ Finset.range p, (u i : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) =
          (u i : ℂ) * ξ₁ ^ i * ∑ j ∈ Finset.range p, ξ₂ ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hz2, mul_zero]
    have hv_z : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p,
        (v j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ i ∈ Finset.range 3, (v j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) =
          (v j : ℂ) * ξ₂ ^ j * ∑ i ∈ Finset.range 3, ξ₁ ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hz1, mul_zero]
    have hexp : ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p, (T i j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) =
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p, (g i j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j)) -
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p, (u i : ℂ) * (ξ₁ ^ i * ξ₂ ^ j)) -
        (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range p, (v j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j)) := by
      simp only [T, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hexp, hgrid, hu_z, hv_z, sub_zero, sub_zero]
  have hT_i2 : ∀ j : ℕ, T 2 j = 0 := fun j => by dsimp [T, u, v]; ring
  have hT_jp : ∀ i : ℕ, T i (p - 1) = 0 := fun i => by dsimp [T, u, v]; ring
  have hT_trunc : ∑ ab : Fin 2 × Fin (p - 1),
      ((T ab.1.val ab.2.val : ℚ) : ℂ) * (ξ₁ ^ ab.1.val * ξ₂ ^ ab.2.val) = 0 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ i : Fin 2, ∑ j : Fin (p - 1),
        ((T i.val j.val : ℚ) : ℂ) * (ξ₁ ^ i.val * ξ₂ ^ j.val) =
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range (p - 1),
          (T i j : ℂ) * (ξ₁ ^ i * ξ₂ ^ j) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp
    rw [h1, ← hTsum]
    have h3 : (3 : ℕ) = 2 + 1 := rfl
    conv_rhs => rw [h3, Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range p, (T 2 j : ℂ) * (ξ₁ ^ 2 * ξ₂ ^ j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hT_i2 j]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp1 : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hp1, Finset.sum_range_succ]
    simp [hT_jp i]
  set e : Fin 2 × Fin (p - 1) → ℂ := fun ab => ξ₁ ^ ab.1.val * ξ₂ ^ ab.2.val
  have hli : LinearIndependent ℚ e := by
    apply rat_linIndep_of_spans_powers (by omega) hω
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.totient_mul hcop,
        Nat.totient_prime Nat.prime_three, Nat.totient_prime hp]
    · intro k _
      rw [hsplit k]
      set S₁ := Submodule.span ℚ (Set.range e)
      have hmem_pair : ∀ i < 2, ∀ j < p - 1, ξ₁ ^ i * ξ₂ ^ j ∈ S₁ := fun i hi j hj =>
        Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
      have hmem_i : ∀ i < 2, ∀ j < p, ξ₁ ^ i * ξ₂ ^ j ∈ S₁ := by
        intro i hi j hj
        by_cases hlt : j < p - 1
        · exact hmem_pair i hi j hlt
        · have hje : j = p - 1 := by omega
          rw [hje, prim_last_pow_eq_neg_sum (by omega) hξ₂, mul_neg, Finset.mul_sum]
          exact Submodule.neg_mem S₁ (Submodule.sum_mem S₁ fun b hb =>
            hmem_pair i hi b (Finset.mem_range.mp hb))
      have hi3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      have hjp : k % p < p := Nat.mod_lt k hp.pos
      by_cases hi2 : k % 3 < 2
      · exact hmem_i (k % 3) hi2 (k % p) hjp
      · have hie : k % 3 = 2 := by omega
        rw [hie, show (2 : ℕ) = 3 - 1 from rfl, prim_last_pow_eq_neg_sum (by norm_num) hξ₁,
          neg_mul, Finset.sum_mul]
        exact Submodule.neg_mem S₁ (Submodule.sum_mem S₁ fun a ha =>
          hmem_i a (Finset.mem_range.mp ha) (k % p) hjp)
  have hT_all : ∀ i < 3, ∀ j < p, T i j = 0 := by
    intro i hi j hj
    by_cases hi2 : i < 2
    · by_cases hj1 : j < p - 1
      · have hq0 := Fintype.linearIndependent_iff.mp hli (fun ab => (T ab.1.val ab.2.val : ℚ))
          (by simpa [e, Algebra.smul_def] using hT_trunc) (⟨i, hi2⟩, ⟨j, hj1⟩)
        exact_mod_cast hq0
      · rw [show j = p - 1 by omega]; exact hT_jp i
    · rw [show i = 2 by omega]; exact hT_i2 j
  refine ⟨u, v, fun k hk => ?_⟩
  have hm1 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
  have hm2 : k % p < p := Nat.mod_lt k hp.pos
  have hidx_eq : idx (k % 3) (k % p) = k := by
    have hme : idx (k % 3) (k % p) ≡ k [MOD 3 * p] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨hidx_mod1 _ hm1 _ hm2, hidx_mod2 _ hm1 _ hm2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hidx_lt _ hm1 _ hm2), Nat.mod_eq_of_lt hk] at hme
  have h0 := hT_all (k % 3) hm1 (k % p) hm2
  dsimp [T, g, S] at h0
  rw [hidx_eq] at h0
  omega

/-- Self-contained Lam-Leung signed CRT-fiber decomposition for `n = 6 * p * q` (`5 ≤ p`, `5 ≤ q`
distinct primes): if `∑_{k < 3*p*q} f(k) * zeta (6*p*q) k = 0` with `f(k) ∈ ℤ`, then
`(-1)^k * f(k) = U(k % p, k % q) + V(k % 3, k % q) + W(k % 3, k % p)` for integer arrays
`U, V, W : ℕ → ℕ → ℤ`. -/
theorem lam_leung_signed_three_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq_ne : p ≠ q) {f : ℕ → ℤ}
    (hsum : ∑ k ∈ Finset.range (3 * p * q), (f k : ℂ) * zeta (6 * p * q) k = 0) :
    ∃ U V W : ℕ → ℕ → ℤ, ∀ k < 3 * p * q,
      (-1 : ℤ) ^ k * f k = U (k % p) (k % q) + V (k % 3) (k % q) + W (k % 3) (k % p) := by
  set M := 3 * p * q
  have hModd : Odd M :=
    Odd.mul (Odd.mul ⟨1, by ring⟩ (hp.odd_of_ne_two (by omega))) (hq.odd_of_ne_two (by omega))
  have h6 : 6 * p * q = 2 * M := by dsimp [M]; ring
  rw [h6] at hsum
  have hMpos : 1 ≤ M := by
    have : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
    dsimp [M]; nlinarith
  rcases signed_sum_to_odd_root hMpos hModd hsum with ⟨hω, hωsum⟩
  set ω : ℂ := -zeta (2 * M) 1
  have hcop3p : Nat.Coprime 3 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd; omega
  have hcop3q : Nat.Coprime 3 q :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd; omega
  have hcoppq : Nat.Coprime p q :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
      hpq_ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hcop3_pq : Nat.Coprime 3 (p * q) := hcop3p.mul_right hcop3q
  have hM_eq : M = 3 * (p * q) := by dsimp [M]; ring
  rw [hM_eq] at hω
  rcases crt_root_split (by norm_num) (Nat.mul_pos hp.pos hq.pos) hcop3_pq hω with
    ⟨ξ₁, ω₂, hξ₁, hω₂, hsp1⟩
  rcases crt_root_split hp.pos hq.pos hcoppq hω₂ with ⟨ξ₂, ξ₃, hξ₂, hξ₃, hsp2⟩
  have hsplit : ∀ k : ℕ, ω ^ k = ξ₁ ^ (k % 3) * ξ₂ ^ (k % p) * ξ₃ ^ (k % q) := by
    intro k
    rw [hsp1 k, hsp2 (k % (p * q)), Nat.mod_mod_of_dvd k (dvd_mul_right p q),
      Nat.mod_mod_of_dvd k (dvd_mul_left q p), mul_assoc]
  set idx : ℕ → ℕ → ℕ → ℕ := fun i a b =>
    (Nat.chineseRemainder hcop3_pq i (Nat.chineseRemainder hcoppq a b).val).val
  have hidx_lt : ∀ i a b : ℕ, idx i a b < M := fun i a b => by
    rw [hM_eq]
    exact Nat.chineseRemainder_lt_mul hcop3_pq i _ (by norm_num)
      (Nat.ne_of_gt (Nat.mul_pos hp.pos hq.pos))
  have hidx_m1 : ∀ i < 3, ∀ a b : ℕ, idx i a b % 3 = i := fun i hi a b => by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using
      (Nat.chineseRemainder hcop3_pq i (Nat.chineseRemainder hcoppq a b).val).prop.1
  have hidx_m2 : ∀ i : ℕ, ∀ a < p, ∀ b : ℕ, idx i a b % p = a := fun i a ha b => by
    have h1 : idx i a b ≡ (Nat.chineseRemainder hcoppq a b).val [MOD p * q] :=
      (Nat.chineseRemainder hcop3_pq i (Nat.chineseRemainder hcoppq a b).val).prop.2
    have h2 : (Nat.chineseRemainder hcoppq a b).val ≡ a [MOD p] :=
      (Nat.chineseRemainder hcoppq a b).prop.1
    have h3 := (h1.of_dvd (dvd_mul_right p q)).trans h2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using h3
  have hidx_m3 : ∀ i a : ℕ, ∀ b < q, idx i a b % q = b := fun i a b hb => by
    have h1 : idx i a b ≡ (Nat.chineseRemainder hcoppq a b).val [MOD p * q] :=
      (Nat.chineseRemainder hcop3_pq i (Nat.chineseRemainder hcoppq a b).val).prop.2
    have h2 : (Nat.chineseRemainder hcoppq a b).val ≡ b [MOD q] :=
      (Nat.chineseRemainder hcoppq a b).prop.2
    have h3 := (h1.of_dvd (dvd_mul_left q p)).trans h2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using h3
  have hidx_self : ∀ k < M, idx (k % 3) (k % p) (k % q) = k := by
    intro k hk
    have hm1 := Nat.mod_lt k (by norm_num : 0 < 3)
    have hm2 := Nat.mod_lt k hp.pos
    have hm3 := Nat.mod_lt k hq.pos
    have hmpq : idx (k % 3) (k % p) (k % q) ≡ k [MOD p * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcoppq).mp
        ⟨hidx_m2 _ _ hm2 _, hidx_m3 _ _ _ hm3⟩
    have hmM : idx (k % 3) (k % p) (k % q) ≡ k [MOD M] := by
      rw [hM_eq]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop3_pq).mp ⟨hidx_m1 _ hm1 _ _, hmpq⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hidx_lt _ _ _), Nat.mod_eq_of_lt hk] at hmM
  set S : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * f k
  set g : ℕ → ℕ → ℕ → ℤ := fun i a b => S (idx i a b)
  set U : ℕ → ℕ → ℤ := fun a b => g 2 a b
  set V : ℕ → ℕ → ℤ := fun i b => g i (p - 1) b - U (p - 1) b
  set W : ℕ → ℕ → ℤ := fun i a => g i a (q - 1) - U a (q - 1) - V i (q - 1)
  set T : ℕ → ℕ → ℕ → ℤ := fun i a b => g i a b - U a b - V i b - W i a
  have hgrid : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
      (g i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) = 0 := by
    rw [← hωsum]
    have hsp : (∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (g i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b)) =
        ∑ x ∈ Finset.range 3 ×ˢ (Finset.range p ×ˢ Finset.range q),
          (g x.1 x.2.1 x.2.2 : ℂ) * (ξ₁ ^ x.1 * ξ₂ ^ x.2.1 * ξ₃ ^ x.2.2) := by
      symm
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_product ..
    rw [hsp]
    refine Finset.sum_bij (fun x _ => idx x.1 x.2.1 x.2.2)
      (fun x _ => Finset.mem_range.mpr (hidx_lt _ _ _)) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      have e1 : x₁.1 = x₂.1 := by
        rw [← hidx_m1 x₁.1 hx₁.1 x₁.2.1 x₁.2.2, ← hidx_m1 x₂.1 hx₂.1 x₂.2.1 x₂.2.2, heq]
      have e2 : x₁.2.1 = x₂.2.1 := by
        rw [← hidx_m2 x₁.1 x₁.2.1 hx₁.2.1 x₁.2.2, ← hidx_m2 x₂.1 x₂.2.1 hx₂.2.1 x₂.2.2, heq]
      have e3 : x₁.2.2 = x₂.2.2 := by
        rw [← hidx_m3 x₁.1 x₁.2.1 x₁.2.2 hx₁.2.2, ← hidx_m3 x₂.1 x₂.2.1 x₂.2.2 hx₂.2.2, heq]
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      exact ⟨(k % 3, (k % p, k % q)), by
        simp [Finset.mem_product, Finset.mem_range, Nat.mod_lt k (by norm_num : 0 < 3),
          Nat.mod_lt k hp.pos, Nat.mod_lt k hq.pos], hidx_self k hklt⟩
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx
      dsimp [g, S]
      rw [hsplit, hidx_m1 _ hx.1, hidx_m2 _ _ hx.2.1, hidx_m3 _ _ _ hx.2.2]
  have hz1 : ∑ i ∈ Finset.range 3, ξ₁ ^ i = 0 := prim_pow_sum_eq_zero (by norm_num) hξ₁
  have hz2 : ∑ a ∈ Finset.range p, ξ₂ ^ a = 0 := prim_pow_sum_eq_zero (by omega) hξ₂
  have hz3 : ∑ b ∈ Finset.range q, ξ₃ ^ b = 0 := prim_pow_sum_eq_zero (by omega) hξ₃
  have hTsum : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
      (T i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) = 0 := by
    have hU : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        (U a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ∑ i ∈ Finset.range 3, (U a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) =
          (U a b : ℂ) * ξ₂ ^ a * ξ₃ ^ b * ∑ i ∈ Finset.range 3, ξ₁ ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hz1, mul_zero]
    have hV : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        (V i b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ∑ a ∈ Finset.range p, (V i b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) =
          (V i b : ℂ) * ξ₁ ^ i * ξ₃ ^ b * ∑ a ∈ Finset.range p, ξ₂ ^ a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hz2, mul_zero]
    have hW : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        (W i a : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      have : ∑ b ∈ Finset.range q, (W i a : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) =
          (W i a : ℂ) * ξ₁ ^ i * ξ₂ ^ a * ∑ b ∈ Finset.range q, ξ₃ ^ b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hz3, mul_zero]
    have hexp : ∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        (T i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) =
        (∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (g i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b)) -
        (∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (U a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b)) -
        (∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (V i b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b)) -
        (∑ i ∈ Finset.range 3, ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (W i a : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b)) := by
      simp only [T, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hexp, hgrid, hU, hV, hW, sub_zero, sub_zero, sub_zero]
  have hTi : ∀ a b : ℕ, T 2 a b = 0 := fun a b => by dsimp [T, U, V, W]; ring
  have hTa : ∀ i b : ℕ, T i (p - 1) b = 0 := fun i b => by dsimp [T, U, V, W]; ring
  have hTb : ∀ i a : ℕ, T i a (q - 1) = 0 := fun i a => by dsimp [T, U, V, W]; ring
  set ι := Fin 2 × Fin (p - 1) × Fin (q - 1)
  set e : ι → ℂ := fun x => ξ₁ ^ x.1.val * ξ₂ ^ x.2.1.val * ξ₃ ^ x.2.2.val
  have hT_trunc : ∑ x : ι, ((T x.1.val x.2.1.val x.2.2.val : ℚ) : ℂ) * e x = 0 := by
    dsimp [ι, e]
    simp only [Fintype.sum_prod_type]
    have h1 : ∑ i : Fin 2, ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        ((T i.val a.val b.val : ℚ) : ℂ) * (ξ₁ ^ i.val * ξ₂ ^ a.val * ξ₃ ^ b.val) =
        ∑ i ∈ Finset.range 2, ∑ a ∈ Finset.range (p - 1), ∑ b ∈ Finset.range (q - 1),
          (T i a b : ℂ) * (ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun b _ => by simp
    rw [h1, ← hTsum]
    conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ]
    have hl1 : ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q,
        (T 2 a b : ℂ) * (ξ₁ ^ 2 * ξ₂ ^ a * ξ₃ ^ b) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hTi a b]
    rw [hl1, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp1 : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hp1, Finset.sum_range_succ]
    have hl2 : ∑ b ∈ Finset.range q, (T i (p - 1) b : ℂ) * (ξ₁ ^ i * ξ₂ ^ (p - 1) * ξ₃ ^ b) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [hTa i b]
    rw [hl2, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq1 : q = (q - 1) + 1 := by omega
    conv_rhs => rw [hq1, Finset.sum_range_succ]
    simp [hTb i a]
  have hωM : IsPrimitiveRoot ω M := by rwa [hM_eq]
  have hli : LinearIndependent ℚ e := by
    apply rat_linIndep_of_spans_powers hMpos hωM
    · dsimp [ι]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, hM_eq, Nat.totient_mul hcop3_pq, Nat.totient_mul hcoppq,
        Nat.totient_prime Nat.prime_three, Nat.totient_prime hp, Nat.totient_prime hq]
    · intro k _
      rw [hsplit k]
      set S₁ := Submodule.span ℚ (Set.range e)
      have h0 : ∀ i < 2, ∀ a < p - 1, ∀ b < q - 1, ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b ∈ S₁ :=
        fun i hi a ha b hb => Submodule.subset_span ⟨(⟨i, hi⟩, ⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      have h1 : ∀ i < 2, ∀ a < p - 1, ∀ b < q, ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b ∈ S₁ := by
        intro i hi a ha b hb
        by_cases hlt : b < q - 1
        · exact h0 i hi a ha b hlt
        · rw [show b = q - 1 by omega, prim_last_pow_eq_neg_sum (by omega) hξ₃, mul_neg,
            Finset.mul_sum]
          exact Submodule.neg_mem S₁ (Submodule.sum_mem S₁ fun c hc =>
            h0 i hi a ha c (Finset.mem_range.mp hc))
      have h2 : ∀ i < 2, ∀ a < p, ∀ b < q, ξ₁ ^ i * ξ₂ ^ a * ξ₃ ^ b ∈ S₁ := by
        intro i hi a ha b hb
        by_cases hlt : a < p - 1
        · exact h1 i hi a hlt b hb
        · rw [show a = p - 1 by omega, prim_last_pow_eq_neg_sum (by omega) hξ₂, mul_neg,
            neg_mul, Finset.mul_sum, Finset.sum_mul]
          exact Submodule.neg_mem S₁ (Submodule.sum_mem S₁ fun c hc =>
            h1 i hi c (Finset.mem_range.mp hc) b hb)
      have hi3 := Nat.mod_lt k (by norm_num : 0 < 3)
      have hap := Nat.mod_lt k hp.pos
      have hbq := Nat.mod_lt k hq.pos
      by_cases hlt : k % 3 < 2
      · exact h2 (k % 3) hlt (k % p) hap (k % q) hbq
      · rw [show k % 3 = 3 - 1 by omega, prim_last_pow_eq_neg_sum (by norm_num) hξ₁, neg_mul,
          neg_mul, Finset.sum_mul, Finset.sum_mul]
        exact Submodule.neg_mem S₁ (Submodule.sum_mem S₁ fun c hc =>
          h2 c (Finset.mem_range.mp hc) (k % p) hap (k % q) hbq)
  have hT_all : ∀ i < 3, ∀ a < p, ∀ b < q, T i a b = 0 := by
    intro i hi a ha b hb
    by_cases hi2 : i < 2
    · by_cases ha1 : a < p - 1
      · by_cases hb1 : b < q - 1
        · have hq0 := Fintype.linearIndependent_iff.mp hli
            (fun x => (T x.1.val x.2.1.val x.2.2.val : ℚ))
            (by simpa [e, Algebra.smul_def] using hT_trunc) (⟨i, hi2⟩, ⟨a, ha1⟩, ⟨b, hb1⟩)
          exact_mod_cast hq0
        · rw [show b = q - 1 by omega]; exact hTb i a
      · rw [show a = p - 1 by omega]; exact hTa i b
    · rw [show i = 2 by omega]; exact hTi a b
  refine ⟨U, V, W, fun k hk => ?_⟩
  have h0 := hT_all (k % 3) (Nat.mod_lt k (by norm_num)) (k % p) (Nat.mod_lt k hp.pos)
    (k % q) (Nat.mod_lt k hq.pos)
  dsimp [T, g, S] at h0
  rw [hidx_self k hk] at h0
  omega

private lemma signed_tail_bounds {f : ℕ → ℤ} {M L k : ℕ} (hk : k < M) (hLk : L < k)
    (htail : ∀ m < M, L < m → f m = 0 ∨ f m = 1) :
    (Even k → 0 ≤ (-1 : ℤ) ^ k * f k ∧ (-1 : ℤ) ^ k * f k ≤ 1) ∧
    (Odd k → -1 ≤ (-1 : ℤ) ^ k * f k ∧ (-1 : ℤ) ^ k * f k ≤ 0) := by
  rcases htail k hk hLk with h0 | h1
  · constructor <;> (intro _; simp [h0])
  · refine ⟨fun he => ?_, fun ho => ?_⟩
    · rw [he.neg_one_pow, h1]; omega
    · rw [ho.neg_one_pow, h1]; omega

/-- Sharp `2 * n / 3 = 4` odd vanishing span barrier for `n = 6`. -/
theorem odd_vanishing_span_ge_two_thirds_six {B : Finset ℕ} (hsub : B ⊆ Finset.range 6)
    (hB : B.Nonempty) (hodd : Odd B.card) (hsum : ∑ k ∈ B, zeta 6 k = 0) :
    4 ≤ B.max' hB - B.min' hB := by
  by_contra hlt
  rcases antipodal_signed_reduction (M := 3) (L := 0) (by norm_num) ⟨1, by ring⟩ (by norm_num)
      hsub hB hodd hsum (by omega) with ⟨f, hfsum, hftail, k, hk, hfk⟩
  rcases signed_sum_to_odd_root (M := 3) (by norm_num) ⟨1, by ring⟩ hfsum with ⟨hω, hωsum⟩
  set ω : ℂ := -zeta (2 * 3) 1
  set S : ℕ → ℤ := fun m => (-1 : ℤ) ^ m * f m
  have h3 : (S 0 : ℂ) + (S 1 : ℂ) * ω + (S 2 : ℂ) * ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, S, add_assoc] using hωsum
  have hω2 : ω ^ 2 = -1 - ω := by
    have h := prim_pow_sum_eq_zero (p := 3) (by norm_num) hω
    simp only [Finset.sum_range_succ, pow_zero, pow_one] at h
    linear_combination h
  rw [hω2] at h3
  have hrel : (((S 0 - S 2 : ℤ) : ℚ) : ℂ) * 1 + (((S 1 - S 2 : ℤ) : ℚ) : ℂ) * ω = 0 := by
    push_cast; linear_combination h3
  have hli : LinearIndependent ℚ (fun i : Fin 2 => ω ^ i.val) := by
    apply rat_linIndep_of_spans_powers (by norm_num) hω
    · rw [Fintype.card_fin, Nat.totient_prime Nat.prime_three]
    · intro m hm
      interval_cases m
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [hω2, sub_eq_add_neg]
        exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span ⟨0, by simp⟩))
          (Submodule.neg_mem _ (Submodule.subset_span ⟨1, by simp⟩))
  have hlin := Fintype.linearIndependent_iff.mp hli (fun i : Fin 2 =>
    if i = 0 then ((S 0 - S 2 : ℤ) : ℚ) else ((S 1 - S 2 : ℤ) : ℚ)) (by
      rw [Fin.sum_univ_two]
      simpa [Algebra.smul_def] using hrel)
  have heq0 : S 0 = S 2 := by
    have : ((S 0 - S 2 : ℤ) : ℚ) = 0 := by simpa using hlin 0
    have hz : S 0 - S 2 = 0 := by exact_mod_cast this
    omega
  have heq1 : S 1 = S 2 := by
    have : ((S 1 - S 2 : ℤ) : ℚ) = 0 := by simpa using hlin 1
    have hz : S 1 - S 2 = 0 := by exact_mod_cast this
    omega
  have hb1 := (signed_tail_bounds (k := 1) (by norm_num) (by norm_num) hftail).2 ⟨0, by ring⟩
  have hb2 := (signed_tail_bounds (k := 2) (by norm_num) (by norm_num) hftail).1 ⟨1, by ring⟩
  have hSk : S k = 0 := by interval_cases k <;> dsimp [S] at * <;> omega
  have hne : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact hfk ((mul_eq_zero.mp hSk).resolve_left hne)

/-- Sharp `2 * n / 3 = 4 * p` odd vanishing span barrier for `n = 6 * p` for every prime
`p ≥ 5`. -/
theorem odd_vanishing_span_ge_two_thirds_two_primes {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {B : Finset ℕ} (hsub : B ⊆ Finset.range (6 * p)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (6 * p) k = 0) :
    4 * p ≤ B.max' hB - B.min' hB := by
  by_contra hlt
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hModd : Odd (3 * p) := Odd.mul ⟨1, by ring⟩ hpodd
  have h6p : 6 * p = 2 * (3 * p) := by ring
  rcases antipodal_signed_reduction (M := 3 * p) (L := p - 1) (by omega) hModd (by omega)
      (by rwa [← h6p]) hB hodd (by rwa [← h6p]) (by omega) with ⟨f, hfsum, hftail, k, hk, hfk⟩
  rw [← h6p] at hfsum
  rcases lam_leung_signed_two_primes hp hp5 hfsum with ⟨u, v, huv⟩
  have hstep : ∀ j < p, Even j → u ((j + p) % 3) ≤ u ((j + 2 * p) % 3) := by
    intro j hj hje
    have hk1_odd : Odd (j + p) := hje.add_odd hpodd
    have hk2_even : Even (j + 2 * p) := hje.add ⟨p, by ring⟩
    have hb1 := (signed_tail_bounds (k := j + p) (by omega) (by omega) hftail).2 hk1_odd
    have hb2 := (signed_tail_bounds (k := j + 2 * p) (by omega) (by omega) hftail).1 hk2_even
    have e1 := huv (j + p) (by omega)
    have e2 := huv (j + 2 * p) (by omega)
    have hm1 : (j + p) % p = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hm2 : (j + 2 * p) % p = j := by
      rw [mul_comm 2 p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hm1] at e1; rw [hm2] at e2
    omega
  have hs0 := hstep 0 (by omega) Even.zero
  have hs2 := hstep 2 (by omega) ⟨1, by ring⟩
  have hs4 := hstep 4 (by omega) ⟨2, by ring⟩
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    by_contra h
    have : p % 3 = 0 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero this)
    omega
  have hu_const : u 1 = u 0 ∧ u 2 = u 0 := by
    rcases hp3 with h1 | h2
    · have m0a : (0 + p) % 3 = 1 := by omega
      have m0b : (0 + 2 * p) % 3 = 2 := by omega
      have m2a : (2 + p) % 3 = 0 := by omega
      have m2b : (2 + 2 * p) % 3 = 1 := by omega
      have m4a : (4 + p) % 3 = 2 := by omega
      have m4b : (4 + 2 * p) % 3 = 0 := by omega
      rw [m0a, m0b] at hs0; rw [m2a, m2b] at hs2; rw [m4a, m4b] at hs4
      omega
    · have m0a : (0 + p) % 3 = 2 := by omega
      have m0b : (0 + 2 * p) % 3 = 1 := by omega
      have m2a : (2 + p) % 3 = 1 := by omega
      have m2b : (2 + 2 * p) % 3 = 0 := by omega
      have m4a : (4 + p) % 3 = 0 := by omega
      have m4b : (4 + 2 * p) % 3 = 2 := by omega
      rw [m0a, m0b] at hs0; rw [m2a, m2b] at hs2; rw [m4a, m4b] at hs4
      omega
  have hu_all : ∀ c < 3, u c = u 0 := by
    intro c hc; interval_cases c <;> omega
  set j := k % p
  have hj : j < p := Nat.mod_lt k hp.pos
  have e1 := huv (j + p) (by omega)
  have e2 := huv (j + 2 * p) (by omega)
  have hm2p : (j + 2 * p) % p = j := by
    rw [mul_comm 2 p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [hu_all _ (Nat.mod_lt _ (by norm_num)), Nat.add_mod_right, Nat.mod_eq_of_lt hj] at e1
  rw [hu_all _ (Nat.mod_lt _ (by norm_num)), hm2p] at e2
  have hv_eq : u 0 + v j = 0 := by
    rcases Nat.even_or_odd j with hje | hjo
    · rcases (signed_tail_bounds (k := j + p) (by omega) (by omega) hftail).2
        (hje.add_odd hpodd) with ⟨_, b1⟩
      rcases (signed_tail_bounds (k := j + 2 * p) (by omega) (by omega) hftail).1
        (hje.add ⟨p, by ring⟩) with ⟨b2, _⟩
      linarith
    · rcases (signed_tail_bounds (k := j + p) (by omega) (by omega) hftail).1
        (hjo.add_odd hpodd) with ⟨b1, _⟩
      rcases (signed_tail_bounds (k := j + 2 * p) (by omega) (by omega) hftail).2
        (hjo.add_even ⟨p, by ring⟩) with ⟨_, b2⟩
      linarith
  have hSk : (-1 : ℤ) ^ k * f k = 0 := by
    rw [huv k hk, hu_all _ (Nat.mod_lt k (by norm_num)), hv_eq]
  exact hfk ((mul_eq_zero.mp hSk).resolve_left (pow_ne_zero k (by norm_num)))

private lemma three_prime_diff_ineq {p q L : ℕ} (hpodd : Odd p) (hqodd : Odd q)
    {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * p * q, L < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * p * q,
      (-1 : ℤ) ^ m * f m = U (m % p) (m % q) + V (m % 3) (m % q) + W (m % 3) (m % p)) :
    let d := (p * q) % 3
    let D (c j : ℕ) : ℤ := V ((c + d) % 3) j - V c j
    let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
    (∀ ka < 2 * p * q, L < ka →
      (Odd ka → E (ka % 3) (ka % p) ≤ D (ka % 3) (ka % q)) ∧
      (Even ka → D (ka % 3) (ka % q) ≤ E (ka % 3) (ka % p))) ∧
    (∀ ka₁ ka₂ : ℕ, ka₁ < 2 * p * q → ka₂ < 2 * p * q →
      L < ka₁ → L < ka₂ →
      Odd ka₁ → Even ka₂ → ka₁ % 3 = ka₂ % 3 → ka₁ % q = ka₂ % q →
      E (ka₁ % 3) (ka₁ % p) ≤ E (ka₁ % 3) (ka₂ % p)) := by
  intro d D E
  have hpq_odd : Odd (p * q) := hpodd.mul hqodd
  have h1 : ∀ ka < 2 * p * q, L < ka →
      (Odd ka → E (ka % 3) (ka % p) ≤ D (ka % 3) (ka % q)) ∧
      (Even ka → D (ka % 3) (ka % q) ≤ E (ka % 3) (ka % p)) := by
    intro ka hka hLka
    set kb := ka + p * q
    have hka_lt : ka < 3 * p * q := by nlinarith
    have hkb_lt : kb < 3 * p * q := by dsimp [kb]; nlinarith
    have hLkb : L < kb := by dsimp [kb]; omega
    have hkb_m3 : kb % 3 = (ka % 3 + d) % 3 := by dsimp [kb, d]; rw [Nat.add_mod]
    have hkb_mp : kb % p = ka % p := by
      dsimp [kb]; rw [mul_comm p q, Nat.add_mul_mod_self_right]
    have hkb_mq : kb % q = ka % q := by dsimp [kb]; rw [Nat.add_mul_mod_self_right]
    have hdiff : (-1 : ℤ) ^ kb * f kb - (-1 : ℤ) ^ ka * f ka =
        D (ka % 3) (ka % q) - E (ka % 3) (ka % p) := by
      rw [hUVW ka hka_lt, hUVW kb hkb_lt, hkb_m3, hkb_mp, hkb_mq]
      dsimp [D, E]; ring
    refine ⟨fun hodd_a => ?_, fun heven_a => ?_⟩
    · rcases (signed_tail_bounds hka_lt hLka hftail).2 hodd_a with ⟨_, ba⟩
      rcases (signed_tail_bounds hkb_lt hLkb hftail).1 (hodd_a.add_odd hpq_odd) with ⟨bb, _⟩
      linarith
    · rcases (signed_tail_bounds hka_lt hLka hftail).1 heven_a with ⟨ba, _⟩
      rcases (signed_tail_bounds hkb_lt hLkb hftail).2 (heven_a.add_odd hpq_odd) with ⟨_, bb⟩
      linarith
  refine ⟨h1, fun ka₁ ka₂ h1lt h2lt h1a h2a ho1 he2 hm3 hmq => ?_⟩
  have g1 := (h1 ka₁ h1lt h1a).1 ho1
  have g2 := (h1 ka₂ h2lt h2a).2 he2
  rw [← hm3, ← hmq] at g2
  exact le_trans g1 g2

private lemma three_prime_zero_of_E_const {p q L : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hL : L < p * q) {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * p * q, L < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * p * q,
      (-1 : ℤ) ^ m * f m = U (m % p) (m % q) + V (m % 3) (m % q) + W (m % 3) (m % p))
    (hE_const : let d := (p * q) % 3
      let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
      ∀ c < 3, ∀ i < p, E c i = E c 0) :
    ∀ k < 3 * p * q, f k = 0 := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  set d := (p * q) % 3
  set D : ℕ → ℕ → ℤ := fun c j => V ((c + d) % 3) j - V c j
  set E : ℕ → ℕ → ℤ := fun c i => W c i - W ((c + d) % 3) i
  have hd12 : d = 1 ∨ d = 2 := by
    have hcop3p : p % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
    have hcop3q : q % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h); omega
    dsimp [d]
    rw [Nat.mul_mod]
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases ‹p % 3 = 1 ∨ p % 3 = 2› with g1 | g1 <;>
      rcases ‹q % 3 = 1 ∨ q % 3 = 2› with g2 | g2 <;> simp [g1, g2]
  have hsumD : ∀ j : ℕ, D 0 j + D 1 j + D 2 j = 0 := by
    intro j; dsimp [D]; rcases hd12 with h | h <;> rw [h] <;> norm_num
  have hsumE : E 0 0 + E 1 0 + E 2 0 = 0 := by
    dsimp [E]; rcases hd12 with h | h <;> rw [h] <;> norm_num
  have hineq := (three_prime_diff_ineq hpodd hqodd hftail hUVW).1
  have hcopq6 : Nat.Coprime q 6 := by
    change Nat.Coprime q (2 * 3)
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd =>
        absurd (Nat.le_of_dvd (by norm_num : 0 < 2) hd) (by omega)
    · exact (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd =>
        absurd (Nat.le_of_dvd (by norm_num : 0 < 3) hd) (by omega)
  have hDE : ∀ c < 3, ∀ j < q, D c j = E c 0 := by
    intro c₀ hc₀ j hj
    set seq : Fin 5 → Fin 6 := fun b => ⟨(p * q + j + b.val * q) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hinj : Function.Injective seq := by
      intro b₁ b₂ heq
      have hv : (p * q + j + b₁.val * q) % 6 = (p * q + j + b₂.val * q) % 6 :=
        congrArg Fin.val heq
      have hm : b₁.val * q ≡ b₂.val * q [MOD 6] :=
        Nat.ModEq.add_left_cancel' (p * q + j) hv
      have hm2 : b₁.val ≡ b₂.val [MOD 6] := by
        rw [mul_comm b₁.val q, mul_comm b₂.val q] at hm
        exact hm.cancel_left_of_coprime hcopq6.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm2
      exact Fin.ext hm2
    have hhit : ∀ r : Fin 6, r ∈ Finset.univ.image seq →
        (r.val % 2 = 1 → E (r.val % 3) 0 ≤ D (r.val % 3) j) ∧
        (r.val % 2 = 0 → D (r.val % 3) j ≤ E (r.val % 3) 0) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨b, -, rfl⟩
      set ka := p * q + j + b.val * q
      have hbq : b.val * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
      have hka_lt2 : ka < 2 * (p * q) := by
        dsimp [ka]
        have : (p - 1) * q + q = p * q := by
          have hp1 : p - 1 + 1 = p := by omega
          nlinarith
        nlinarith
      have hka_lt : ka < 2 * p * q := by linarith
      have hLka : L < ka := by dsimp [ka]; omega
      have hm3 : (seq b).val % 3 = ka % 3 := by
        dsimp [seq, ka]; exact Nat.mod_mod_of_dvd _ (by norm_num)
      have hm2 : (seq b).val % 2 = ka % 2 := by
        dsimp [seq, ka]; exact Nat.mod_mod_of_dvd _ (by norm_num)
      have hmq : ka % q = j := by
        rw [show ka = j + (p + b.val) * q by dsimp [ka]; ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hstep := hineq ka hka_lt hLka
      rw [hmq, hE_const (ka % 3) (Nat.mod_lt _ (by norm_num)) (ka % p) (Nat.mod_lt _ hp.pos)]
        at hstep
      rw [hm3, hm2]
      exact ⟨fun ho => hstep.1 (Nat.odd_iff.mpr ho), fun he => hstep.2 (Nat.even_iff.mpr he)⟩
    set img := Finset.univ.image seq
    have hcard5 : img.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcompl1 : (Finset.univ \ img).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard5]
    rcases Finset.card_eq_one.mp hcompl1 with ⟨miss, hmiss⟩
    have hmem_of_ne : ∀ r : Fin 6, r ≠ miss → r ∈ img := by
      intro r hr
      by_contra hnot
      have : r ∈ Finset.univ \ img := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hmiss, Finset.mem_singleton] at this
      exact hr this
    have hpair : ∀ c < 3, c ≠ miss.val % 3 → D c j = E c 0 := by
      intro c hc hne
      let r_ev : Fin 6 := ⟨if c = 0 then 0 else if c = 1 then 4 else 2, by split_ifs <;> omega⟩
      let r_od : Fin 6 := ⟨if c = 0 then 3 else if c = 1 then 1 else 5, by split_ifs <;> omega⟩
      have hev_m3 : r_ev.val % 3 = c := by dsimp [r_ev]; interval_cases c <;> norm_num
      have hod_m3 : r_od.val % 3 = c := by dsimp [r_od]; interval_cases c <;> norm_num
      have hev_m2 : r_ev.val % 2 = 0 := by dsimp [r_ev]; interval_cases c <;> norm_num
      have hod_m2 : r_od.val % 2 = 1 := by dsimp [r_od]; interval_cases c <;> norm_num
      have g1 := (hhit r_ev (hmem_of_ne r_ev (fun h => hne (by rw [← hev_m3, h])))).2 hev_m2
      have g2 := (hhit r_od (hmem_of_ne r_od (fun h => hne (by rw [← hod_m3, h])))).1 hod_m2
      rw [hev_m3] at g1; rw [hod_m3] at g2
      omega
    have hsd := hsumD j
    have hm3 : miss.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases (show miss.val % 3 = 0 ∨ miss.val % 3 = 1 ∨ miss.val % 3 = 2 by omega) with
      h0 | h1 | h2
    · have e1 := hpair 1 (by norm_num) (by omega)
      have e2 := hpair 2 (by norm_num) (by omega)
      interval_cases c₀ <;> omega
    · have e0 := hpair 0 (by norm_num) (by omega)
      have e2 := hpair 2 (by norm_num) (by omega)
      interval_cases c₀ <;> omega
    · have e0 := hpair 0 (by norm_num) (by omega)
      have e1 := hpair 1 (by norm_num) (by omega)
      interval_cases c₀ <;> omega
  have hshift : ∀ m < 2 * p * q,
      (-1 : ℤ) ^ (m + p * q) * f (m + p * q) = (-1 : ℤ) ^ m * f m := by
    intro m hm
    have h1 := hUVW m (by nlinarith)
    have h2 := hUVW (m + p * q) (by nlinarith)
    have hm3 : (m + p * q) % 3 = (m % 3 + d) % 3 := by dsimp [d]; rw [Nat.add_mod]
    have hmp : (m + p * q) % p = m % p := by rw [mul_comm p q, Nat.add_mul_mod_self_right]
    have hmq : (m + p * q) % q = m % q := Nat.add_mul_mod_self_right m p q
    rw [hm3, hmp, hmq] at h2
    have hde : D (m % 3) (m % q) = E (m % 3) (m % p) := by
      exact (hDE _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ hq.pos)).trans
        (hE_const _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ hp.pos)).symm
    dsimp [D, E] at hde
    linarith
  have hpq_odd : Odd (p * q) := hpodd.mul hqodd
  have hzero_base : ∀ r < p * q, (-1 : ℤ) ^ r * f r = 0 := by
    intro r hr
    have s1 := hshift r (by nlinarith)
    have s2 := hshift (r + p * q) (by nlinarith)
    rw [show r + p * q + p * q = r + 2 * (p * q) by ring] at s2
    rcases Nat.even_or_odd r with hre | hro
    · have b1 := (signed_tail_bounds (k := r + p * q) (by nlinarith) (by omega) hftail).2
        (hre.add_odd hpq_odd)
      have b2 := (signed_tail_bounds (k := r + 2 * (p * q)) (by nlinarith) (by omega) hftail).1
        (hre.add ⟨p * q, by ring⟩)
      omega
    · have b1 := (signed_tail_bounds (k := r + p * q) (by nlinarith) (by omega) hftail).1
        (hro.add_odd hpq_odd)
      have b2 := (signed_tail_bounds (k := r + 2 * (p * q)) (by nlinarith) (by omega) hftail).2
        (hro.add_even ⟨p * q, by ring⟩)
      omega
  intro k hk
  have hSk : (-1 : ℤ) ^ k * f k = 0 := by
    by_cases h1 : k < p * q
    · exact hzero_base k h1
    · have hge1 : p * q ≤ k := Nat.le_of_not_lt h1
      by_cases h2 : k < 2 * p * q
      · have hlt1 : k - p * q < p * q := by
          have : k < p * q + p * q := by linarith
          exact Nat.sub_lt_left_of_lt_add hge1 this
        rw [← Nat.sub_add_cancel hge1, hshift (k - p * q) (by linarith)]
        exact hzero_base (k - p * q) hlt1
      · have hge2 : 2 * p * q ≤ k := Nat.le_of_not_lt h2
        have hlt2 : k - p * q < 2 * p * q :=
          Nat.sub_lt_left_of_lt_add hge1 (by linarith)
        have hge12 : p * q ≤ k - p * q :=
          Nat.le_sub_of_add_le (by linarith)
        have hlt12 : k - p * q - p * q < p * q :=
          Nat.sub_lt_left_of_lt_add hge12 (by linarith)
        conv_lhs => rw [← Nat.sub_add_cancel hge1]
        rw [hshift (k - p * q) hlt2]
        conv_lhs => rw [← Nat.sub_add_cancel hge12]
        rw [hshift (k - p * q - p * q) (by linarith)]
        exact hzero_base (k - p * q - p * q) hlt12
  exact (mul_eq_zero.mp hSk).resolve_left (pow_ne_zero k (by norm_num))

private lemma const_of_step_le {p s : ℕ} (hp : 0 < p) (hcop : Nat.Coprime s p) {g : ℕ → ℤ}
    (hstep : ∀ i < p, g i ≤ g ((i + s) % p)) :
    ∀ i < p, g i = g 0 := by
  have hiter : ∀ m : ℕ, ∀ i < p, g i ≤ g ((i + m * s) % p) := by
    intro m
    induction m with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ m ih =>
      intro i hi
      refine le_trans (ih i hi) ?_
      have h1 := hstep ((i + m * s) % p) (Nat.mod_lt _ hp)
      have hmod : ((i + m * s) % p + s) % p = (i + (m + 1) * s) % p := by
        rw [Nat.mod_add_mod, show i + m * s + s = i + (m + 1) * s by ring]
      rwa [hmod] at h1
  have hreach : ∀ a < p, ∀ b < p, g a ≤ g b := by
    intro a ha b hb
    set x := (Nat.chineseRemainder hcop 0 (b + p - a)).val
    have hxs : s ∣ x := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using
      (Nat.chineseRemainder hcop 0 (b + p - a)).prop.1)
    rcases hxs with ⟨m, hm⟩
    have hxp : (a + m * s) % p = b := by
      rw [mul_comm m s, ← hm]
      have h2 : x ≡ b + p - a [MOD p] := (Nat.chineseRemainder hcop 0 (b + p - a)).prop.2
      have h3 : a + x ≡ a + (b + p - a) [MOD p] := h2.add_left a
      rw [show a + (b + p - a) = b + p by omega] at h3
      rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hb] at h3
      exact h3
    have := hiter m a ha
    rwa [hxp] at this
  exact fun i hi => le_antisymm (hreach i hi 0 hp) (hreach 0 hp i hi)

private lemma E_const_of_large_gap {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq_ne : p ≠ q) (hgap : 6 * p ≤ (p - 3) * q)
    {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * p * q, p * q - 1 < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * p * q,
      (-1 : ℤ) ^ m * f m = U (m % p) (m % q) + V (m % 3) (m % q) + W (m % 3) (m % p)) :
    let d := (p * q) % 3
    let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
    ∀ c < 3, ∀ i < p, E c i = E c 0 := by
  intro d E c hc
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hpq_odd : Odd (p * q) := hpodd.mul hqodd
  have hedge := (three_prime_diff_ineq (L := p * q - 1) hpodd hqodd hftail hUVW).2
  have hcopp6 : Nat.Coprime p 6 := by
    change Nat.Coprime p (2 * 3)
    exact Nat.Coprime.mul_right
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
        absurd (Nat.le_of_dvd (by norm_num : 0 < 2) hd) (by omega))
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
        absurd (Nat.le_of_dvd (by norm_num : 0 < 3) hd) (by omega))
  have hcop3q_p : Nat.Coprime (3 * q) p := Nat.Coprime.mul_left
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd; omega)
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd =>
      hpq_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm)
  refine const_of_step_le hp.pos hcop3q_p fun i hi => ?_
  set target6 : ℕ := (Nat.chineseRemainder (show Nat.Coprime 2 3 by norm_num) 0
    ((c + 3 - (p * q) % 3) % 3)).val
  set a : ℕ := (Nat.chineseRemainder hcopp6 i target6).val
  have ha_lt : a < 6 * p := by
    rw [mul_comm 6 p]
    exact Nat.chineseRemainder_lt_mul hcopp6 i target6 (Nat.ne_of_gt hp.pos) (by norm_num)
  have ha_mod_p : a % p = i := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using (Nat.chineseRemainder hcopp6 i target6).prop.1
  have ha_even : Even a := by
    have h1 : a ≡ target6 [MOD 6] := (Nat.chineseRemainder hcopp6 i target6).prop.2
    have h2 : target6 ≡ 0 [MOD 2] :=
      (Nat.chineseRemainder (show Nat.Coprime 2 3 by norm_num) 0 _).prop.1
    have h3 := (h1.of_dvd (by norm_num : 2 ∣ 6)).trans h2
    exact Nat.even_iff.mpr (by simpa [Nat.ModEq] using h3)
  have ha_mod3 : (a + p * q) % 3 = c := by
    have h1 : a ≡ target6 [MOD 6] := (Nat.chineseRemainder hcopp6 i target6).prop.2
    have h2 : target6 ≡ (c + 3 - (p * q) % 3) % 3 [MOD 3] :=
      (Nat.chineseRemainder (show Nat.Coprime 2 3 by norm_num) 0 _).prop.2
    have h3 : a % 3 = (c + 3 - (p * q) % 3) % 3 := by
      have := (h1.of_dvd (by norm_num : 3 ∣ 6)).trans h2
      simpa [Nat.ModEq] using this
    rw [Nat.add_mod, h3]
    omega
  have ha3q : a + 3 * q < p * q := by
    have : (p - 3) * q + 3 * q = p * q := by
      have hp3 : p - 3 + 3 = p := by omega
      nlinarith
    omega
  set ka₁ := a + p * q
  set ka₂ := a + 3 * q + p * q
  have h1 := hedge ka₁ ka₂ (by dsimp [ka₁]; nlinarith) (by dsimp [ka₂]; nlinarith)
    (by dsimp [ka₁]; omega) (by dsimp [ka₂]; omega)
    (ha_even.add_odd hpq_odd)
    ((ha_even.add_odd (Odd.mul ⟨1, by ring⟩ hqodd)).add_odd hpq_odd)
    (by dsimp [ka₁, ka₂]; omega)
    (by
      dsimp [ka₁, ka₂]
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right])
  have hk1p : ka₁ % p = i := by
    dsimp [ka₁]; rw [mul_comm p q, Nat.add_mul_mod_self_right, ha_mod_p]
  have hk2p : ka₂ % p = (i + 3 * q) % p := by
    dsimp [ka₂]; rw [mul_comm p q, Nat.add_mul_mod_self_right, Nat.add_mod, ha_mod_p,
      Nat.add_mod_mod]
  rwa [ha_mod3, hk1p, hk2p] at h1

private lemma sum_zero_triple_lock {E : ℕ → ℕ → ℤ} {a b : ℕ}
    (hsum : ∀ i : ℕ, E 0 i + E 1 i + E 2 i = 0)
    (h0 : E 0 a ≤ E 0 b) (h1 : E 1 a ≤ E 1 b) (h2 : E 2 a ≤ E 2 b) :
    E 0 a = E 0 b ∧ E 1 a = E 1 b ∧ E 2 a = E 2 b := by
  have sa := hsum a
  have sb := hsum b
  omega

private lemma E_const_5_13 {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * 5 * 13, 64 < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * 5 * 13,
      (-1 : ℤ) ^ m * f m = U (m % 5) (m % 13) + V (m % 3) (m % 13) + W (m % 3) (m % 5)) :
    let d := (5 * 13) % 3
    let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
    ∀ c < 3, ∀ i < 5, E c i = E c 0 := by
  intro d E
  have hedge := (three_prime_diff_ineq (p := 5) (q := 13) (L := 64)
    ⟨2, by ring⟩ ⟨6, by ring⟩ hftail hUVW).2
  have step : ∀ c i₁ i₂ ka₁ ka₂ : ℕ,
      ka₁ < 130 ∧ ka₂ < 130 ∧ 64 < ka₁ ∧ 64 < ka₂ ∧ ka₁ % 2 = 1 ∧ ka₂ % 2 = 0 ∧
      ka₁ % 3 = c ∧ ka₂ % 3 = c ∧ ka₁ % 13 = ka₂ % 13 ∧ ka₁ % 5 = i₁ ∧ ka₂ % 5 = i₂ →
      E c i₁ ≤ E c i₂ := by
    rintro c i₁ i₂ ka₁ ka₂ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩
    have h := hedge ka₁ ka₂ g1 g2 g3 g4 (Nat.odd_iff.mpr g5) (Nat.even_iff.mpr g6)
      (g7.trans g8.symm) g9
    rwa [g7, g10, g11] at h
  have a01 : E 0 0 ≤ E 0 1 := step 0 0 1 105 66 (by omega)
  have a12 : E 0 1 ≤ E 0 2 := step 0 1 2 111 72 (by omega)
  have a23 : E 0 2 ≤ E 0 3 := step 0 2 3 117 78 (by omega)
  have a34 : E 0 3 ≤ E 0 4 := step 0 3 4 123 84 (by omega)
  have a40 : E 0 4 ≤ E 0 0 := step 0 4 0 129 90 (by omega)
  have b04 : E 2 0 ≤ E 2 4 := step 2 0 4 65 104 (by omega)
  have b43 : E 2 4 ≤ E 2 3 := step 2 4 3 89 128 (by omega)
  have b32 : E 2 3 ≤ E 2 2 := step 2 3 2 83 122 (by omega)
  have b21 : E 2 2 ≤ E 2 1 := step 2 2 1 77 116 (by omega)
  have b10 : E 2 1 ≤ E 2 0 := step 2 1 0 71 110 (by omega)
  have hsumE : ∀ i : ℕ, E 0 i + E 1 i + E 2 i = 0 := by
    intro i; dsimp [E, d]; norm_num
  intro c hc i hi
  have hs := hsumE i
  have h0 := hsumE 0
  interval_cases c <;> interval_cases i <;> omega

private lemma E_const_5_11 {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * 5 * 11, 54 < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * 5 * 11,
      (-1 : ℤ) ^ m * f m = U (m % 5) (m % 11) + V (m % 3) (m % 11) + W (m % 3) (m % 5)) :
    let d := (5 * 11) % 3
    let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
    ∀ c < 3, ∀ i < 5, E c i = E c 0 := by
  intro d E
  have hedge := (three_prime_diff_ineq (p := 5) (q := 11) (L := 54)
    ⟨2, by ring⟩ ⟨5, by ring⟩ hftail hUVW).2
  have step : ∀ c i₁ i₂ ka₁ ka₂ : ℕ,
      ka₁ < 110 ∧ ka₂ < 110 ∧ 54 < ka₁ ∧ 54 < ka₂ ∧ ka₁ % 2 = 1 ∧ ka₂ % 2 = 0 ∧
      ka₁ % 3 = c ∧ ka₂ % 3 = c ∧ ka₁ % 11 = ka₂ % 11 ∧ ka₁ % 5 = i₁ ∧ ka₂ % 5 = i₂ →
      E c i₁ ≤ E c i₂ := by
    rintro c i₁ i₂ ka₁ ka₂ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩
    have h := hedge ka₁ ka₂ g1 g2 g3 g4 (Nat.odd_iff.mpr g5) (Nat.even_iff.mpr g6)
      (g7.trans g8.symm) g9
    rwa [g7, g10, g11] at h
  have a02 : E 0 0 ≤ E 0 2 := step 0 0 2 105 72 (by omega)
  have a20 : E 0 2 ≤ E 0 0 := step 0 2 0 57 90 (by omega)
  have a03 : E 0 0 ≤ E 0 3 := step 0 0 3 75 108 (by omega)
  have a30 : E 0 3 ≤ E 0 0 := step 0 3 0 93 60 (by omega)
  have a31 : E 0 3 ≤ E 0 1 := step 0 3 1 63 96 (by omega)
  have a42 : E 0 4 ≤ E 0 2 := step 0 4 2 69 102 (by omega)
  have b03 : E 1 0 ≤ E 1 3 := step 1 0 3 55 88 (by omega)
  have b30 : E 1 3 ≤ E 1 0 := step 1 3 0 103 70 (by omega)
  have b31 : E 1 3 ≤ E 1 1 := step 1 3 1 73 106 (by omega)
  have b13 : E 1 1 ≤ E 1 3 := step 1 1 3 91 58 (by omega)
  have b14 : E 1 1 ≤ E 1 4 := step 1 1 4 61 94 (by omega)
  have b41 : E 1 4 ≤ E 1 1 := step 1 4 1 109 76 (by omega)
  have b20 : E 1 2 ≤ E 1 0 := step 1 2 0 67 100 (by omega)
  have c14 : E 2 1 ≤ E 2 4 := step 2 1 4 71 104 (by omega)
  have c41 : E 2 4 ≤ E 2 1 := step 2 4 1 89 56 (by omega)
  have c42 : E 2 4 ≤ E 2 2 := step 2 4 2 59 92 (by omega)
  have c24 : E 2 2 ≤ E 2 4 := step 2 2 4 107 74 (by omega)
  have c02 : E 2 0 ≤ E 2 2 := step 2 0 2 95 62 (by omega)
  have hsumE : ∀ i : ℕ, E 0 i + E 1 i + E 2 i = 0 := by
    intro i; dsimp [E, d]; norm_num
  have l01 := sum_zero_triple_lock hsumE (by omega) (by omega) (by omega) (a := 0) (b := 1)
  have l41 := sum_zero_triple_lock hsumE (by omega) (by omega) (by omega) (a := 4) (b := 1)
  have l21 := sum_zero_triple_lock hsumE (by omega) (by omega) (by omega) (a := 2) (b := 1)
  intro c hc i hi
  have hs := hsumE i
  have h0 := hsumE 0
  have h3 := hsumE 3
  interval_cases c <;> interval_cases i <;> omega

private lemma E_const_5_7_L27 {f : ℕ → ℤ} {U V W : ℕ → ℕ → ℤ}
    (hftail : ∀ m < 3 * 5 * 7, 27 < m → f m = 0 ∨ f m = 1)
    (hUVW : ∀ m < 3 * 5 * 7,
      (-1 : ℤ) ^ m * f m = U (m % 5) (m % 7) + V (m % 3) (m % 7) + W (m % 3) (m % 5)) :
    let d := (5 * 7) % 3
    let E (c i : ℕ) : ℤ := W c i - W ((c + d) % 3) i
    ∀ c < 3, ∀ i < 5, E c i = E c 0 := by
  intro d E
  set D : ℕ → ℕ → ℤ := fun c j => V ((c + d) % 3) j - V c j
  have hfull := three_prime_diff_ineq (p := 5) (q := 7) (L := 27)
    ⟨2, by ring⟩ ⟨3, by ring⟩ hftail hUVW
  have step : ∀ c i₁ i₂ ka₁ ka₂ : ℕ,
      ka₁ < 70 ∧ ka₂ < 70 ∧ 27 < ka₁ ∧ 27 < ka₂ ∧ ka₁ % 2 = 1 ∧ ka₂ % 2 = 0 ∧
      ka₁ % 3 = c ∧ ka₂ % 3 = c ∧ ka₁ % 7 = ka₂ % 7 ∧ ka₁ % 5 = i₁ ∧ ka₂ % 5 = i₂ →
      E c i₁ ≤ E c i₂ := by
    rintro c i₁ i₂ ka₁ ka₂ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩
    have h := hfull.2 ka₁ ka₂ g1 g2 g3 g4 (Nat.odd_iff.mpr g5) (Nat.even_iff.mpr g6)
      (g7.trans g8.symm) g9
    rwa [g7, g10, g11] at h
  have a01 : E 0 0 ≤ E 0 1 := step 0 0 1 45 66 (by omega)
  have a10 : E 0 1 ≤ E 0 0 := step 0 1 0 51 30 (by omega)
  have a21 : E 0 2 ≤ E 0 1 := step 0 2 1 57 36 (by omega)
  have a32 : E 0 3 ≤ E 0 2 := step 0 3 2 63 42 (by omega)
  have a34 : E 0 3 ≤ E 0 4 := step 0 3 4 33 54 (by omega)
  have a43 : E 0 4 ≤ E 0 3 := step 0 4 3 69 48 (by omega)
  have b12 : E 1 1 ≤ E 1 2 := step 1 1 2 31 52 (by omega)
  have b21 : E 1 2 ≤ E 1 1 := step 1 2 1 67 46 (by omega)
  have b10 : E 1 1 ≤ E 1 0 := step 1 1 0 61 40 (by omega)
  have b04 : E 1 0 ≤ E 1 4 := step 1 0 4 55 34 (by omega)
  have b34 : E 1 3 ≤ E 1 4 := step 1 3 4 43 64 (by omega)
  have b43 : E 1 4 ≤ E 1 3 := step 1 4 3 49 28 (by omega)
  have c04 : E 2 0 ≤ E 2 4 := step 2 0 4 65 44 (by omega)
  have c40 : E 2 4 ≤ E 2 0 := step 2 4 0 29 50 (by omega)
  have c01 : E 2 0 ≤ E 2 1 := step 2 0 1 35 56 (by omega)
  have c12 : E 2 1 ≤ E 2 2 := step 2 1 2 41 62 (by omega)
  have c23 : E 2 2 ≤ E 2 3 := step 2 2 3 47 68 (by omega)
  have c32 : E 2 3 ≤ E 2 2 := step 2 3 2 53 32 (by omega)
  have s0 : E 0 0 + E 1 0 + E 2 0 = 0 := by dsimp [E, d]; norm_num
  have s1 : E 0 1 + E 1 1 + E 2 1 = 0 := by dsimp [E, d]; norm_num
  have s2 : E 0 2 + E 1 2 + E 2 2 = 0 := by dsimp [E, d]; norm_num
  have s3 : E 0 3 + E 1 3 + E 2 3 = 0 := by dsimp [E, d]; norm_num
  have s4 : E 0 4 + E 1 4 + E 2 4 = 0 := by dsimp [E, d]; norm_num
  have d0 : E 0 2 ≤ D 0 1 := (hfull.1 57 (by norm_num) (by norm_num)).1 ⟨28, by ring⟩
  have d1 : E 1 3 ≤ D 1 1 := (hfull.1 43 (by norm_num) (by norm_num)).1 ⟨21, by ring⟩
  have d2 : E 2 4 ≤ D 2 1 := (hfull.1 29 (by norm_num) (by norm_num)).1 ⟨14, by ring⟩
  have sD : D 0 1 + D 1 1 + D 2 1 = 0 := by dsimp [D, d]; norm_num
  intro c hc i hi
  interval_cases c <;> interval_cases i <;> omega

private lemma nat_prime_five : Nat.Prime 5 := by
  rw [Nat.prime_def_lt']
  refine ⟨by norm_num, fun m hm2 hlt hdvd => ?_⟩
  interval_cases m <;> omega

private lemma nat_prime_seven : Nat.Prime 7 := by
  rw [Nat.prime_def_lt']
  refine ⟨by norm_num, fun m hm2 hlt hdvd => ?_⟩
  interval_cases m <;> omega

private lemma not_nat_prime_of_mul {a b n : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : a * b = n) :
    ¬ Nat.Prime n := by
  rw [← h]
  exact Nat.not_prime_mul ha hb

/-- Sharp `2 * n / 3 = 4 * p * q` odd vanishing span barrier for `n = 6 * p * q` for every pair of
primes `5 ≤ p < q` with `(p, q) ≠ (5, 7)`. -/
theorem odd_vanishing_span_ge_two_thirds_three_primes {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hpq : p < q) (hne57 : ¬ (p = 5 ∧ q = 7))
    {B : Finset ℕ} (hsub : B ⊆ Finset.range (6 * p * q)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (6 * p * q) k = 0) :
    4 * p * q ≤ B.max' hB - B.min' hB := by
  by_contra hlt
  have hModd : Odd (3 * p * q) :=
    (Odd.mul ⟨1, by ring⟩ (hp.odd_of_ne_two (by omega))).mul (hq.odd_of_ne_two (by omega))
  have h6 : 6 * p * q = 2 * (3 * p * q) := by ring
  have hpq_pos : 1 ≤ p * q := by nlinarith
  have hLlt : p * q - 1 < 3 * p * q := lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith)
  have hsp : B.max' hB - B.min' hB ≤ 3 * p * q + (p * q - 1) := by
    have hlt' : B.max' hB - B.min' hB < 3 * p * q + (p * q - 1) + 1 := by
      rw [add_assoc, Nat.sub_add_cancel hpq_pos]; linarith
    exact Nat.lt_succ_iff.mp hlt'
  rcases antipodal_signed_reduction (M := 3 * p * q) (L := p * q - 1) (by nlinarith) hModd
      hLlt (by rwa [← h6]) hB hodd (by rwa [← h6]) hsp with
    ⟨f, hfsum, hftail, k, hk, hfk⟩
  rw [← h6] at hfsum
  rcases lam_leung_signed_three_primes hp hq hp5 (by omega) (by omega) hfsum with ⟨U, V, W, hUVW⟩
  have hE : ∀ c < 3, ∀ i < p,
      W c i - W ((c + (p * q) % 3) % 3) i = W c 0 - W ((c + (p * q) % 3) % 3) 0 := by
    by_cases hp_eq5 : p = 5
    · subst hp_eq5
      by_cases hq15 : 15 ≤ q
      · exact E_const_of_large_gap hp hq hp5 (by omega) (by omega) (by omega) hftail hUVW
      · have hq_cases : q = 11 ∨ q = 13 := by
          have : 6 ≤ q ∧ q ≤ 14 := by omega
          interval_cases q
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 3 = 6 by norm_num)) hq
          · exfalso; exact hne57 ⟨rfl, rfl⟩
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 4 = 8 by norm_num)) hq
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 3 * 3 = 9 by norm_num)) hq
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 5 = 10 by norm_num)) hq
          · exact Or.inl rfl
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 6 = 12 by norm_num)) hq
          · exact Or.inr rfl
          · exfalso; exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 7 = 14 by norm_num)) hq
        rcases hq_cases with rfl | rfl
        · exact E_const_5_11 hftail hUVW
        · exact E_const_5_13 hftail hUVW
    · have hp7 : 7 ≤ p := by
        by_contra hlt7
        have : p = 6 := by omega
        subst this
        exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 3 = 6 by norm_num)) hp
      have hq11 : 11 ≤ q := by
        have hq8 : 8 ≤ q := by omega
        by_contra hlt11
        interval_cases q
        · exact not_nat_prime_of_mul (by norm_num) (by norm_num) (show 2 * 4 = 8 by norm_num) hq
        · exact not_nat_prime_of_mul (by norm_num) (by norm_num) (show 3 * 3 = 9 by norm_num) hq
        · exact not_nat_prime_of_mul (by norm_num) (by norm_num) (show 2 * 5 = 10 by norm_num) hq
      have hgap : 6 * p ≤ (p - 3) * q := by
        have h1 : (p - 3) * 11 ≤ (p - 3) * q := Nat.mul_le_mul_left (p - 3) hq11
        omega
      exact E_const_of_large_gap hp hq hp5 (by omega) (by omega) hgap hftail hUVW
  exact hfk (three_prime_zero_of_E_const hp hq hp5 (by omega) (by omega) hftail hUVW hE k hk)

/-- Sharp minimum odd vanishing span `133 = (19 / 30) * 210` for `n = 210`: every nonempty
odd-cardinality subset `B ⊆ {0, ..., 209}` with `∑ k ∈ B, zeta 210 k = 0` has
`133 ≤ max B - min B` (attained with equality by `E23`). -/
theorem odd_vanishing_span_ge_133_210 {B : Finset ℕ} (hsub : B ⊆ Finset.range 210)
    (hB : B.Nonempty) (hodd : Odd B.card) (hsum : ∑ k ∈ B, zeta 210 k = 0) :
    133 ≤ B.max' hB - B.min' hB := by
  by_contra hlt
  rcases antipodal_signed_reduction (M := 105) (L := 27) (by norm_num) ⟨52, by ring⟩ (by norm_num)
      hsub hB hodd hsum (by omega) with ⟨f, hfsum, hftail, k, hk, hfk⟩
  have h5 : Nat.Prime 5 := nat_prime_five
  have h7 : Nat.Prime 7 := nat_prime_seven
  rcases lam_leung_signed_three_primes h5 h7 (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hfsum) with ⟨U, V, W, hUVW⟩
  have hE := E_const_5_7_L27 (by simpa using hftail) hUVW
  exact hfk (three_prime_zero_of_E_const (L := 27) h5 h7 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hftail) hUVW hE k (by omega))

private lemma classify_primeFactors_le_four {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hcard : n.primeFactors.card ≤ 4) :
    n.primeFactors = {2, 3} ∨
    (∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ n.primeFactors = {2, 3, p}) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ n.primeFactors = {2, 3, p, q}) := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h6, Nat.ne_of_gt hn⟩
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by norm_num) h6, Nat.ne_of_gt hn⟩
  set R : Finset ℕ := n.primeFactors \ {2, 3}
  have hsub23 : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hR_card : R.card ≤ 2 := by
    have : R.card = n.primeFactors.card - ({2, 3} : Finset ℕ).card :=
      Finset.card_sdiff_of_subset hsub23
    have hc23 : ({2, 3} : Finset ℕ).card = 2 := by norm_num
    omega
  have hR_ge5 : ∀ p ∈ R, Nat.Prime p ∧ 5 ≤ p := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpf, hnot⟩
    have hpr := (Nat.mem_primeFactors.mp hpf).1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    refine ⟨hpr, ?_⟩
    have := hpr.two_le
    by_contra hlt5
    have : p = 4 := by omega
    subst this
    exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 2 = 4 by norm_num)) hpr
  have hunion : n.primeFactors = {2, 3} ∪ R := by
    ext x; simp only [R, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hrc : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hrc with h0 | h1 | h2c
  · left
    rw [hunion, Finset.card_eq_zero.mp h0, Finset.union_empty]
  · right; left
    rcases Finset.card_eq_one.mp h1 with ⟨p, hpR⟩
    have ⟨hpr, hp5⟩ := hR_ge5 p (hpR ▸ Finset.mem_singleton_self p)
    refine ⟨p, hpr, hp5, ?_⟩
    rw [hunion, hpR]; ext x; simp
  · right; right
    rcases Finset.card_eq_two.mp h2c with ⟨p, q, hpq_ne, hpqR⟩
    have ⟨hpr, hp5⟩ := hR_ge5 p (hpqR ▸ Finset.mem_insert_self p {q})
    have ⟨hqr, hq5⟩ := hR_ge5 q (hpqR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    by_cases hlt : p < q
    · refine ⟨p, q, hpr, hqr, hp5, hlt, ?_⟩
      rw [hunion, hpqR]; ext x; simp; tauto
    · refine ⟨q, p, hqr, hpr, hq5, by omega, ?_⟩
      rw [hunion, hpqR]; ext x; simp; tauto

private lemma factor_out_squarefree_radical {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hpf : n.primeFactors = S) :
    let n₀ := ∏ p ∈ S, p
    0 < n₀ ∧ (∃ d : ℕ, 0 < d ∧ n = d * n₀ ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ n₀) := by
  intro n₀
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (Nat.mem_primeFactors.mp (hpf ▸ hp)).1
  have hn₀_pos : 0 < n₀ := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hdvd : n₀ ∣ n := by
    refine Finset.prod_primes_dvd n (fun p hp => (hS_prime p hp).prime) fun p hp => ?_
    exact (Nat.mem_primeFactors.mp (hpf ▸ hp)).2.1
  rcases hdvd with ⟨d, hnd⟩
  have hd_pos : 0 < d := by nlinarith
  refine ⟨hn₀_pos, d, hd_pos, by linarith, ?_⟩
  intro p hp hpd
  have hpn : p ∣ n := hnd ▸ dvd_mul_of_dvd_right hpd n₀
  have hpS : p ∈ S := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpn, Nat.ne_of_gt hn⟩
  exact Finset.dvd_prod_of_mem _ hpS

/-- Sharp `(19 / 30) * n` minimum odd vanishing span for all `n` with radical `210` (i.e.
`n = 2^a * 3^b * 5^c * 7^e` with `a, b, c, e ≥ 1`): every nonempty odd-cardinality vanishing subset
`B ⊆ {0, ..., n - 1}` satisfies `19 * n ≤ 30 * (max B - min B)`, and equality holds for the
`23`-element dilated set `E23.image ((n / 210) * ·)`. -/
theorem odd_vanishing_min_span_rad_210 {n : ℕ} (hn : 0 < n)
    (hpf : n.primeFactors = {2, 3, 5, 7}) :
    (∀ B : Finset ℕ, B ⊆ Finset.range n → ∀ hB : B.Nonempty,
      Odd B.card → (∑ k ∈ B, zeta n k = 0) → 19 * n ≤ 30 * (B.max' hB - B.min' hB)) ∧
    (∃ B : Finset ℕ, ∃ hB : B.Nonempty,
      B ⊆ Finset.range n ∧ B.card = 23 ∧ (∑ k ∈ B, zeta n k = 0) ∧
      30 * (B.max' hB - B.min' hB) = 19 * n) := by
  have hfac := factor_out_squarefree_radical hn hpf
  have hprod : (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p) = 210 := by
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  rcases hfac.2 with ⟨d, hd, hnd, hpr⟩
  rw [hprod] at hnd hpr
  subst hnd
  refine ⟨?_, ?_⟩
  · intro B hsub hB hodd hsum
    rcases odd_span_decimate (by norm_num) hd hpr hsub hB hodd hsum with
      ⟨B₀, hB₀, hsub₀, hodd₀, hsum₀, hle⟩
    have h133 := odd_vanishing_span_ge_133_210 hsub₀ hB₀ hodd₀ hsum₀
    nlinarith
  · set B : Finset ℕ := E23.image (fun e => d * e)
    have hBne : B.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, zero_mem_E23, by ring⟩⟩
    have hBsub : B ⊆ Finset.range (d * 210) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      have := mem_E23_le e he
      exact Finset.mem_range.mpr (by nlinarith)
    have hinj : Function.Injective (fun e : ℕ => d * e) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
    have hBcard : B.card = 23 := by
      rw [Finset.card_image_of_injective E23 hinj, card_E23]
    have hBsum : ∑ k ∈ B, zeta (d * 210) k = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h), mul_comm d 210]
      exact sum_E23_zeta_mul_eq_zero hd
    have hmin : B.min' hBne = 0 :=
      le_antisymm (Finset.min'_le B 0 (Finset.mem_image.mpr ⟨0, zero_mem_E23, by ring⟩))
        (Nat.zero_le _)
    have hmax : B.max' hBne = 133 * d := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le B hBne _ fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        have := mem_E23_le e he
        nlinarith
      · exact Finset.le_max' B (133 * d)
          (Finset.mem_image.mpr ⟨133, mem_133_E23, by ring⟩)
    refine ⟨B, hBne, hBsub, hBcard, hBsum, ?_⟩
    rw [hmax, hmin]
    omega

/-- Complete `ω(n) ≤ 4` radical dichotomy for short-arc odd vanishing sums of roots of unity: for
every positive multiple `n` of `6` with at most four distinct prime factors, a nonempty
odd-cardinality subset `B ⊆ {0, ..., n - 1}` satisfying `∑ k ∈ B, zeta n k = 0` and
`3 * (max B - min B) < 2 * n` exists if and only if `n.primeFactors = {2, 3, 5, 7}`. -/
theorem odd_vanishing_span_dichotomy_le_four_primes {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hcard : n.primeFactors.card ≤ 4) :
    (∃ B : Finset ℕ, ∃ hB : B.Nonempty,
      B ⊆ Finset.range n ∧ Odd B.card ∧ (∑ k ∈ B, zeta n k = 0) ∧
      3 * (B.max' hB - B.min' hB) < 2 * n) ↔
      n.primeFactors = {2, 3, 5, 7} := by
  constructor
  · rintro ⟨B, hB, hsub, hodd, hsum, hlt⟩
    rcases classify_primeFactors_le_four hn h6 hcard with
      h23 | ⟨p, hp, hp5, h23p⟩ | ⟨p, q, hp, hq, hp5, hpq, h23pq⟩
    · rcases (factor_out_squarefree_radical hn h23).2 with ⟨d, hd, hnd, hpr⟩
      have hprod : (∏ r ∈ ({2, 3} : Finset ℕ), r) = 6 := by norm_num
      rw [hprod] at hnd hpr
      subst hnd
      rcases odd_span_decimate (by norm_num) hd hpr hsub hB hodd hsum with
        ⟨B₀, hB₀, hsub₀, hodd₀, hsum₀, hle⟩
      have h4 := odd_vanishing_span_ge_two_thirds_six hsub₀ hB₀ hodd₀ hsum₀
      nlinarith
    · rcases (factor_out_squarefree_radical hn h23p).2 with ⟨d, hd, hnd, hpr⟩
      have hprod : (∏ r ∈ ({2, 3, p} : Finset ℕ), r) = 6 * p := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton]
        ring
      rw [hprod] at hnd hpr
      subst hnd
      rcases odd_span_decimate (by omega) hd hpr hsub hB hodd hsum with
        ⟨B₀, hB₀, hsub₀, hodd₀, hsum₀, hle⟩
      have h4p := odd_vanishing_span_ge_two_thirds_two_primes hp hp5 hsub₀ hB₀ hodd₀ hsum₀
      nlinarith
    · by_cases h57 : p = 5 ∧ q = 7
      · rcases h57 with ⟨rfl, rfl⟩
        exact h23pq
      · rcases (factor_out_squarefree_radical hn h23pq).2 with ⟨d, hd, hnd, hpr⟩
        have hprod : (∏ r ∈ ({2, 3, p, q} : Finset ℕ), r) = 6 * p * q := by
          rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_insert (by simp; omega), Finset.prod_singleton]
          ring
        rw [hprod] at hnd hpr
        subst hnd
        rcases odd_span_decimate (by nlinarith) hd hpr hsub hB hodd hsum with
          ⟨B₀, hB₀, hsub₀, hodd₀, hsum₀, hle⟩
        have h4pq := odd_vanishing_span_ge_two_thirds_three_primes hp hq hp5 hpq h57
          hsub₀ hB₀ hodd₀ hsum₀
        nlinarith
  · intro hpf
    rcases (odd_vanishing_min_span_rad_210 hn hpf).2 with ⟨B, hB, hsub, hBcard, hsum, heq⟩
    exact ⟨B, hB, hsub, ⟨11, by omega⟩, hsum, by omega⟩

/-- Consequence for the `n / 3` leading-ones barrier: for every positive multiple `n` of `6` with
`n.primeFactors.card ≤ 4` and `n.primeFactors ≠ {2, 3, 5, 7}`, and every odd `m ∈ {2, ..., n - 2}`,
no feasible subset `A` contains `Finset.range (n / 3)`. -/
theorem odd_prefix_third_barrier_of_ne_rad_210 {n m : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hcard : n.primeFactors.card ≤ 4) (hne : n.primeFactors ≠ {2, 3, 5, 7})
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) {A : Finset ℕ} (hA : IsFeasible n m A) :
    ¬ (Finset.range (n / 3) ⊆ A) := by
  intro hpref
  set B := Finset.range n \ A
  have hBsub : B ⊆ Finset.range n := Finset.sdiff_subset
  have hBcard : B.card = n - m := by
    rw [Finset.card_sdiff_of_subset hA.1, Finset.card_range, hA.2.1]
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBodd : Odd B.card := by
    rcases h6 with ⟨q, rfl⟩
    rcases hmo with ⟨t, rfl⟩
    exact ⟨3 * q - t - 1, by omega⟩
  have hBsum : ∑ k ∈ B, zeta n k = 0 := sum_sdiff_zeta_eq_zero (by omega) hA.1 hA.2.2
  have hmin : n / 3 ≤ B.min' hBne := by
    have hm := Finset.min'_mem B hBne
    rw [Finset.mem_sdiff] at hm
    by_contra hlt
    exact hm.2 (hpref (Finset.mem_range.mpr (by omega)))
  have hmax : B.max' hBne < n := Finset.mem_range.mp (hBsub (Finset.max'_mem B hBne))
  have hspan : 3 * (B.max' hBne - B.min' hBne) < 2 * n := by
    rcases h6 with ⟨q, rfl⟩
    omega
  exact hne ((odd_vanishing_span_dichotomy_le_four_primes hn h6 hcard).mp
    ⟨B, hBne, hBsub, hBodd, hBsum, hspan⟩)

/-- Minimality of `n = 210`: for every positive `n < 210` divisible by `6` (all `34` multiples
`6, 12, ..., 204`) and every odd `m ∈ {2, ..., n - 2}`, no feasible subset `A` contains
`Finset.range (n / 3)`, whereas `counterexample210` contains `Finset.range 76 ⊇ Finset.range 70` at
`n = 210`. -/
theorem odd_prefix_third_barrier_lt_210 {n m : ℕ} (hn0 : 0 < n) (hn : n < 210) (h6 : 6 ∣ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) {A : Finset ℕ} (hA : IsFeasible n m A) :
    ¬ (Finset.range (n / 3) ⊆ A) := by
  have hcard : n.primeFactors.card ≤ 3 := by
    by_contra hgt
    rcases Finset.exists_subset_card_eq (show 4 ≤ n.primeFactors.card by omega) with
      ⟨S, hSsub, hScard⟩
    have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hSsub hp)).1
    have hdvd : (∏ p ∈ S, p) ∣ n := Finset.prod_primes_dvd n (fun p hp => (hS_pr p hp).prime)
      fun p hp => (Nat.mem_primeFactors.mp (hSsub hp)).2.1
    have hle : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hn0 hdvd
    set S' := (S.erase 2).erase 3
    have hcard_ge : 2 ≤ S'.card := by
      have h1 : (S.erase 2).card ≥ S.card - 1 := Finset.pred_card_le_card_erase
      have h2 : S'.card ≥ (S.erase 2).card - 1 := Finset.pred_card_le_card_erase
      omega
    rcases Finset.exists_subset_card_eq hcard_ge with ⟨T, hTsub, hTcard⟩
    rcases Finset.card_eq_two.mp hTcard with ⟨p, q, hpq_ne, rfl⟩
    have hpS' : p ∈ S' := hTsub (Finset.mem_insert_self p {q})
    have hqS' : q ∈ S' := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hp_ge5 : 5 ≤ p := by
      simp only [S', Finset.mem_erase] at hpS'
      have hpr := hS_pr p hpS'.2.2
      have := hpr.two_le
      by_contra h
      have : p = 4 := by omega
      subst this
      exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 2 = 4 by norm_num)) hpr
    have hq_ge5 : 5 ≤ q := by
      simp only [S', Finset.mem_erase] at hqS'
      have hpr := hS_pr q hqS'.2.2
      have := hpr.two_le
      by_contra h
      have : q = 4 := by omega
      subst this
      exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 2 = 4 by norm_num)) hpr
    have hpq35 : 35 ≤ p * q := by
      by_cases hlt : p < q
      · have hq7 : 7 ≤ q := by
          by_contra h7
          have : q = 6 := by omega
          subst this
          simp only [S', Finset.mem_erase] at hqS'
          exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 3 = 6 by norm_num)) (hS_pr 6 hqS'.2.2)
        nlinarith
      · have hp7 : 7 ≤ p := by
          by_contra h7
          have : p = 6 := by omega
          subst this
          simp only [S', Finset.mem_erase] at hpS'
          exact (not_nat_prime_of_mul (by norm_num) (by norm_num)
            (show 2 * 3 = 6 by norm_num)) (hS_pr 6 hpS'.2.2)
        nlinarith
    have h6pq_dvd : 6 * (p * q) ∣ n := by
      have hpS : p ∈ S := by simp only [S', Finset.mem_erase] at hpS'; exact hpS'.2.2
      have hqS : q ∈ S := by simp only [S', Finset.mem_erase] at hqS'; exact hqS'.2.2
      have hpr_p := hS_pr p hpS
      have hpr_q := hS_pr q hqS
      have hcop_pq : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hpr_p).mpr fun hd =>
        hpq_ne ((Nat.prime_dvd_prime_iff_eq hpr_p hpr_q).mp hd)
      have hcop6 : Nat.Coprime 6 (p * q) := by
        refine (Nat.Coprime.mul_right ?_ ?_)
        · exact Nat.Coprime.mul_left
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_p).mp hd; omega)
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr_p).mp hd; omega)
        · exact Nat.Coprime.mul_left
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_q).mp hd; omega)
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr_q).mp hd; omega)
      have hpn : p ∣ n := (Nat.mem_primeFactors.mp (hSsub hpS)).2.1
      have hqn : q ∣ n := (Nat.mem_primeFactors.mp (hSsub hqS)).2.1
      exact hcop6.mul_dvd_of_dvd_of_dvd h6 (hcop_pq.mul_dvd_of_dvd_of_dvd hpn hqn)
    have := Nat.le_of_dvd hn0 h6pq_dvd
    omega
  have hne : n.primeFactors ≠ {2, 3, 5, 7} := by
    intro heq
    have hc : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by norm_num
    rw [heq, hc] at hcard
    omega
  exact odd_prefix_third_barrier_of_ne_rad_210 hn0 h6 (by omega) hne hm2 hmn hmo hA

end Mathoverflow504554

end
