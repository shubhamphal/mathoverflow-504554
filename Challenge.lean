module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathoverflow504554

noncomputable def zeta (n k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))

def IsFeasible (n m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range n ∧ A.card = m ∧ ∑ k ∈ A, zeta n k = 0

def IndLexLe (n : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ i < n, (i ∈ A ↔ i ∈ B)) ∨
    ∃ j < n, (∀ i < j, (i ∈ A ↔ i ∈ B)) ∧ j ∉ A ∧ j ∈ B

def IndLexLt (n : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ j < n, (∀ i < j, (i ∈ A ↔ i ∈ B)) ∧ j ∉ A ∧ j ∈ B

def IsLexMax (n m : ℕ) (A : Finset ℕ) : Prop :=
  IsFeasible n m A ∧ ∀ B : Finset ℕ, IsFeasible n m B → IndLexLe n B A

def evenCandidate (n m : ℕ) : Finset ℕ :=
  Finset.range (m / 2) ∪ Finset.Ico (n / 2) (n / 2 + m / 2)

def greedyPairStep (n : ℕ) (st : Finset ℕ × ℕ) (i : ℕ) : Finset ℕ × ℕ :=
  if st.2 = 0 then st
  else if i ∉ st.1 ∧ i + n / 2 ∉ st.1 then
    (insert i (insert (i + n / 2) st.1), st.2 - 1)
  else st

def oddCandidate (n m k : ℕ) : Finset ℕ :=
  ((List.range (n / 2)).foldl (greedyPairStep n)
    ({k, k + n / 3, k + 2 * (n / 3)}, (m - 3) / 2)).1

theorem indLexLt_irrefl (n : ℕ) (A : Finset ℕ) : ¬ IndLexLt n A A := by
  sorry

theorem indLexLt_trans {n : ℕ} {A B C : Finset ℕ}
    (hAB : IndLexLt n A B) (hBC : IndLexLt n B C) : IndLexLt n A C := by
  sorry

theorem indLexLe_not_iff_indLexLt (n : ℕ) (A B : Finset ℕ) :
    ¬ IndLexLe n A B ↔ IndLexLt n B A := by
  sorry

theorem indLexLe_total (n : ℕ) (A B : Finset ℕ) : IndLexLe n A B ∨ IndLexLe n B A := by
  sorry

theorem indLexLe_antisymm {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hB : B ⊆ Finset.range n)
    (hAB : IndLexLe n A B) (hBA : IndLexLe n B A) : A = B := by
  sorry

theorem evenCandidate_isFeasible {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) :
    IsFeasible n m (evenCandidate n m) := by
  sorry

theorem oddCandidate_isFeasible {n m k : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) (hk : k < n / 3) :
    IsFeasible n m (oddCandidate n m k) := by
  sorry

theorem oddCandidate_not_range_third_subset {n m k : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hk : k < n / 3) :
    ∃ j < n / 3, j ∉ oddCandidate n m k := by
  sorry

def E23 : Finset ℕ :=
  {0, 2, 3, 4, 5, 7, 8, 9, 11, 34, 41, 73, 92, 95, 99, 122, 124, 125, 126, 128, 129, 131, 133}

theorem card_E23 : E23.card = 23 := by
  sorry

theorem zero_mem_E23 : 0 ∈ E23 := by
  sorry

theorem mem_133_E23 : 133 ∈ E23 := by
  sorry

theorem mem_E23_le : ∀ e ∈ E23, e ≤ 133 := by
  sorry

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
  sorry

theorem sum_E23_zeta_mul_eq_zero {d : ℕ} (hd : 0 < d) :
    ∑ e ∈ E23, zeta (210 * d) (d * e) = 0 := by
  sorry

def counterexample210 : Finset ℕ :=
  Finset.range 210 \ E23.image (fun e => 76 + e)

theorem counterexample210_isFeasible : IsFeasible 210 187 counterexample210 := by
  sorry

theorem range_76_subset_counterexample210 :
    Finset.range 76 ⊆ counterexample210 ∧ 76 ∉ counterexample210 := by
  sorry

theorem counterexample210_strictly_beats_all {k : ℕ} (hk : k < 70) :
    IndLexLt 210 (oddCandidate 210 187 k) counterexample210 := by
  sorry

theorem infinite_family_210_dvd_max_prefix {d : ℕ} (hd : 0 < d) :
    let B : Finset ℕ := E23.image (fun e => 76 * d + d * e)
    let A : Finset ℕ := Finset.range (210 * d) \ B
    IsFeasible (210 * d) (210 * d - 23) A ∧
      Finset.range (76 * d) ⊆ A ∧
      ∀ k < 70 * d, IndLexLt (210 * d) (oddCandidate (210 * d) (210 * d - 23) k) A := by
  sorry

theorem infinite_family_210_dvd_odd_range {d m : ℕ} (hd : 0 < d) (hmo : Odd m)
    (hlo : 140 * d + 11 ≤ m) (hhi : m ≤ 210 * d - 23) :
    ∃ A : Finset ℕ, IsFeasible (210 * d) m A ∧
      Finset.range (70 * d) ⊆ A ∧
      ∀ k < 70 * d, IndLexLt (210 * d) (oddCandidate (210 * d) m k) A := by
  sorry

def IsFracFeasible (n : ℕ) (w : ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, 0 ≤ a k ∧ a k ≤ 1) ∧
    (∑ k : Fin n, a k = w) ∧
    (∑ k : Fin n, (a k : ℂ) * zeta n k.val = 0)

def FracLexLe {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  a = b ∨ ∃ j : Fin n, (∀ i : Fin n, i < j → a i = b i) ∧ a j < b j

def indVec (n : ℕ) (A : Finset ℕ) (k : Fin n) : ℝ :=
  if k.val ∈ A then 1 else 0

theorem evenCandidate_unique_frac_lexMax {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) {a : Fin n → ℝ}
    (ha : IsFracFeasible n (m : ℝ) a) :
    FracLexLe a (indVec n (evenCandidate n m)) := by
  sorry

theorem evenCandidate_unique_lexMax {n m : ℕ} (hn : 4 ≤ n) (hne : Even n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hme : Even m) :
    IsLexMax n m (evenCandidate n m) ∧
      ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n (evenCandidate n m) A →
        A = evenCandidate n m := by
  sorry

def optTriangleIndex (q t : ℕ) : ℕ :=
  if t < q then 0
  else if t ≤ 2 * q - 2 then t - q + 1
  else q - 1

theorem oddCandidate_opt_closed_form {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3) :
    let k := optTriangleIndex q t
    let T : Finset ℕ := {k, k + 2 * q, k + 4 * q}
    let P : Finset ℕ :=
      if t < q then Finset.Ico 1 (t + 1)
      else if t ≤ 2 * q - 2 then (Finset.range (t + 1)).erase k
      else ((Finset.range (t + 2)).erase (q - 1)).erase (2 * q - 1)
    oddCandidate (6 * q) (2 * t + 3) k = T ∪ P ∪ P.image (fun i => i + 3 * q) := by
  sorry

theorem oddCandidate_opt_leading_ones {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3) :
    let A := oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)
    let L := min (t + 1) (2 * q - 1)
    Finset.range L ⊆ A ∧ L ∉ A := by
  sorry

theorem oddCandidate_unique_best_k {q t k : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3)
    (hk : k < 2 * q) (hne : k ≠ optTriangleIndex q t) :
    IndLexLt (6 * q) (oddCandidate (6 * q) (2 * t + 3) k)
      (oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)) := by
  sorry

theorem mathoverflow_504554 :
    ¬ (∀ n : ℕ, 0 < n → 6 ∣ n →
        ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
          (Even m →
            ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n A (evenCandidate n m)) ∧
          (Odd m →
            ∀ k : ℕ, k < n / 3 →
              (∀ k' : ℕ, k' < n / 3 → IndLexLe n (oddCandidate n m k') (oddCandidate n m k)) →
              ∀ A : Finset ℕ, IsFeasible n m A → IndLexLe n A (oddCandidate n m k))) := by
  sorry

theorem odd_frac_prefix_ceiling {n t : ℕ} (hn : 6 ≤ n) (hne : Even n) (ht : t ≤ n / 2 - 3)
    {a : Fin n → ℝ} (ha : IsFracFeasible n ((2 * t + 3 : ℕ) : ℝ) a) :
    ¬ (∀ i : Fin n, i.val < t + 2 → a i = 1) := by
  sorry

theorem odd_prefix_exact_le_two_thirds {q t : ℕ} (hq : 0 < q) (ht : t ≤ 3 * q - 3)
    (ht2 : t ≤ 2 * q - 2) :
    Finset.range (t + 1) ⊆
        oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t) ∧
      ∀ A : Finset ℕ, IsFeasible (6 * q) (2 * t + 3) A → ¬ (Finset.range (t + 2) ⊆ A) := by
  sorry

theorem oddCandidate_unique_lexMax_three {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    IsLexMax n 3 (oddCandidate n 3 0) ∧
      ∀ A : Finset ℕ, IsFeasible n 3 A → IndLexLe n (oddCandidate n 3 0) A →
        A = oddCandidate n 3 0 := by
  sorry

theorem oddCandidate_unique_lexMax_sub_three {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    IsLexMax n (n - 3) (oddCandidate n (n - 3) (n / 6 - 1)) ∧
      ∀ A : Finset ℕ, IsFeasible n (n - 3) A →
        IndLexLe n (oddCandidate n (n - 3) (n / 6 - 1)) A →
        A = oddCandidate n (n - 3) (n / 6 - 1) := by
  sorry

theorem odd_vanishing_span_gt_half {n : ℕ} (hn : 3 ≤ n) {B : Finset ℕ}
    (hsub : B ⊆ Finset.range n) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta n k = 0) :
    n < 2 * (B.max' hB - B.min' hB) := by
  sorry

theorem threeSmooth_vanishing_iff_cosets (u v : ℕ) {A : Finset ℕ}
    (hA : A ⊆ Finset.range (6 * (2 ^ u * 3 ^ v))) :
    let q := 2 ^ u * 3 ^ v
    let ind (c r : ℕ) : ℤ := if c + r * q ∈ A then 1 else 0
    (∑ k ∈ A, zeta (6 * q) k = 0) ↔
      ∀ c < q, ind c 0 - ind c 3 = ind c 2 - ind c 5 ∧
        ind c 2 - ind c 5 = ind c 4 - ind c 1 := by
  sorry

theorem threeSmooth_odd_unique_lexMax (u v : ℕ) {t : ℕ}
    (ht : t ≤ 3 * (2 ^ u * 3 ^ v) - 3) :
    let q := 2 ^ u * 3 ^ v
    let A₀ := oddCandidate (6 * q) (2 * t + 3) (optTriangleIndex q t)
    IsLexMax (6 * q) (2 * t + 3) A₀ ∧
      ∀ A : Finset ℕ, IsFeasible (6 * q) (2 * t + 3) A → IndLexLe (6 * q) A₀ A → A = A₀ := by
  sorry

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
  sorry

theorem vanishing_iff_decimated_fibers {n₀ d : ℕ} (hn₀ : 0 < n₀) (hd : 0 < d)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ n₀) {B : Finset ℕ}
    (hB : B ⊆ Finset.range (d * n₀)) :
    (∑ k ∈ B, zeta (d * n₀) k = 0) ↔
      ∀ r < d, ∑ j ∈ (Finset.range n₀).filter (fun j => j * d + r ∈ B), zeta n₀ j = 0 := by
  sorry

theorem lam_leung_signed_two_primes {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) {f : ℕ → ℤ}
    (hsum : ∑ k ∈ Finset.range (3 * p), (f k : ℂ) * zeta (6 * p) k = 0) :
    ∃ u v : ℕ → ℤ, ∀ k < 3 * p, (-1 : ℤ) ^ k * f k = u (k % 3) + v (k % p) := by
  sorry

theorem lam_leung_signed_three_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq_ne : p ≠ q) {f : ℕ → ℤ}
    (hsum : ∑ k ∈ Finset.range (3 * p * q), (f k : ℂ) * zeta (6 * p * q) k = 0) :
    ∃ U V W : ℕ → ℕ → ℤ, ∀ k < 3 * p * q,
      (-1 : ℤ) ^ k * f k = U (k % p) (k % q) + V (k % 3) (k % q) + W (k % 3) (k % p) := by
  sorry

theorem odd_vanishing_span_ge_two_thirds_six {B : Finset ℕ} (hsub : B ⊆ Finset.range 6)
    (hB : B.Nonempty) (hodd : Odd B.card) (hsum : ∑ k ∈ B, zeta 6 k = 0) :
    4 ≤ B.max' hB - B.min' hB := by
  sorry

theorem odd_vanishing_span_ge_two_thirds_two_primes {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {B : Finset ℕ} (hsub : B ⊆ Finset.range (6 * p)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (6 * p) k = 0) :
    4 * p ≤ B.max' hB - B.min' hB := by
  sorry

theorem odd_vanishing_span_ge_two_thirds_three_primes {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hpq : p < q) (hne57 : ¬ (p = 5 ∧ q = 7))
    {B : Finset ℕ} (hsub : B ⊆ Finset.range (6 * p * q)) (hB : B.Nonempty) (hodd : Odd B.card)
    (hsum : ∑ k ∈ B, zeta (6 * p * q) k = 0) :
    4 * p * q ≤ B.max' hB - B.min' hB := by
  sorry

theorem odd_vanishing_span_ge_133_210 {B : Finset ℕ} (hsub : B ⊆ Finset.range 210)
    (hB : B.Nonempty) (hodd : Odd B.card) (hsum : ∑ k ∈ B, zeta 210 k = 0) :
    133 ≤ B.max' hB - B.min' hB := by
  sorry

theorem odd_vanishing_min_span_rad_210 {n : ℕ} (hn : 0 < n)
    (hpf : n.primeFactors = {2, 3, 5, 7}) :
    (∀ B : Finset ℕ, B ⊆ Finset.range n → ∀ hB : B.Nonempty,
      Odd B.card → (∑ k ∈ B, zeta n k = 0) → 19 * n ≤ 30 * (B.max' hB - B.min' hB)) ∧
    (∃ B : Finset ℕ, ∃ hB : B.Nonempty,
      B ⊆ Finset.range n ∧ B.card = 23 ∧ (∑ k ∈ B, zeta n k = 0) ∧
      30 * (B.max' hB - B.min' hB) = 19 * n) := by
  sorry

theorem odd_vanishing_span_dichotomy_le_four_primes {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hcard : n.primeFactors.card ≤ 4) :
    (∃ B : Finset ℕ, ∃ hB : B.Nonempty,
      B ⊆ Finset.range n ∧ Odd B.card ∧ (∑ k ∈ B, zeta n k = 0) ∧
      3 * (B.max' hB - B.min' hB) < 2 * n) ↔
      n.primeFactors = {2, 3, 5, 7} := by
  sorry

theorem odd_prefix_third_barrier_of_ne_rad_210 {n m : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (hcard : n.primeFactors.card ≤ 4) (hne : n.primeFactors ≠ {2, 3, 5, 7})
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) {A : Finset ℕ} (hA : IsFeasible n m A) :
    ¬ (Finset.range (n / 3) ⊆ A) := by
  sorry

theorem odd_prefix_third_barrier_lt_210 {n m : ℕ} (hn0 : 0 < n) (hn : n < 210) (h6 : 6 ∣ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) (hmo : Odd m) {A : Finset ℕ} (hA : IsFeasible n m A) :
    ¬ (Finset.range (n / 3) ⊆ A) := by
  sorry

end Mathoverflow504554

end
