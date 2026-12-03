# mathoverflow-504554

Lean 4 formalization resolving [MathOverflow question 504554](https://mathoverflow.net/questions/504554)
(posed by `John_zyj` on December 2, 2025) in the negative, together with matching
optimality and short-arc cyclotomic span classification theorems. For `6 | n` and
`m in {2, ..., n - 2}`, feasible `m`-element subsets `A` of `{0, ..., n - 1}` with
`sum_{k in A} exp(2 * pi * i * k / n) = 0` are ordered left-to-right by their
`{0, 1}^n` indicator vectors with `1 > 0`.

## Main Results

All 14 public definitions and 44 exported theorems live in namespace
`Mathoverflow504554` in `Mathoverflow504554.lean`:

- **Disproof and `210 | n` infinite family** (`poly_E23_identity`,
  `counterexample210_isFeasible`, `counterexample210_strictly_beats_all`,
  `mathoverflow_504554`, `infinite_family_210_dvd_max_prefix`,
  `infinite_family_210_dvd_odd_range`): a 23-element set `E23` in `{0, ..., 133}`
  yields a feasible subset at `(n, m) = (210, 187)` with 76 leading ones (beating
  the candidate maximum of 69), and for every `n = 210 * d` (`d >= 1`) yields
  `76 * d` leading ones at `m = 210 * d - 23` and counterexamples at all `35 * d - 16`
  consecutive odd `m` in `[140 * d + 11, 210 * d - 23]`.
- **Even cardinality optimality** (`evenCandidate_unique_frac_lexMax`,
  `evenCandidate_unique_lexMax`): for all even `n >= 4` and even `m in {2, ..., n - 2}`,
  `evenCandidate n m` is the unique lexicographic maximizer over both the continuous
  polytope in `[0, 1]^n` and the discrete family.
- **Odd candidate regimes and prefix bounds** (`oddCandidate_unique_best_k`,
  `odd_frac_prefix_ceiling`, `odd_prefix_exact_le_two_thirds`,
  `oddCandidate_unique_lexMax_three`, `oddCandidate_unique_lexMax_sub_three`,
  `odd_vanishing_span_gt_half`): unique three-regime optimal shift `optTriangleIndex`,
  continuous prefix ceiling `t + 1`, unique optimality at `m = 3` and `m = n - 3`,
  and universal odd half-circle span bound `2 * (max B - min B) > n`.
- **Three-smooth positive theorem** (`threeSmooth_unique_lexMax`): unique optimality
  of the candidate construction for every `n = 2^a * 3^b` (`a, b >= 1`) and every
  `m in {2, ..., n - 2}`.
- **Four-prime short-arc dichotomy and sharp `(19/30) * n` span**
  (`vanishing_iff_decimated_fibers`, `lam_leung_signed_two_primes`,
  `lam_leung_signed_three_primes`, `odd_vanishing_span_dichotomy_le_four_primes`,
  `odd_vanishing_min_span_rad_210`, `odd_prefix_third_barrier_lt_210`): among
  multiples `n` of 6 with at most four distinct prime factors, an odd vanishing
  subset of span `< 2 * n / 3` exists iff `n.primeFactors = {2, 3, 5, 7}`, with
  exact minimum odd span `(19/30) * n`; hence `n = 210` is the smallest multiple
  of 6 admitting an odd feasible subset with at least `n / 3` leading ones.

The companion paper is in `paper/mathoverflow_504554.pdf` (source in
`paper/mathoverflow_504554.tex`), and metadata is in `formalization.yaml`.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Challenge-solution checking is configured in `comparator.json` against
`Challenge.lean` and `Solution.lean`.

## Authors and License

Authors: Shubham Milind Phal and Gemini (Google DeepMind).
Licensed under Apache-2.0 (see `LICENSE`).
