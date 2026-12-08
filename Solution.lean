/-
  Erdős 675 — Solution skeleton (scaffold, sorry-marked TODOs).
  Mirrors Challenge.lean. NOTHING IS PROVED YET; nothing here has been
  Lean-checked (see README.md for build status).

  CORRECTION TO THE SCAN: the scan entry said "choose t divisible by p² for
  all p ≤ n (CRT) so the squarefree status is preserved at small primes;
  choose the remaining factor by CRT to avoid introducing new squared prime
  factors". That is WRONG as stated: a finite CRT can only exclude finitely
  many primes, but a prime ℓ > n with ℓ² ∣ a + t is possible for unboundedly
  many ℓ, so no finite CRT closes the argument. The classical proof (Ho,
  "Squarefree translates and Erdős Problem 675", §4, proof of Prop. 1.3(i))
  is a COUNTING / sieve argument, not a CRT construction:

    * P := ∏_{p ≤ N} p². Look for t = P·m.
    * Non-squarefree a ≤ N are handled automatically: if p² ∣ a then
      p ≤ N (since a ≤ N), so p² ∣ P ∣ t and p² ∣ a + t.
    * For squarefree a ∈ B := {squarefree a ∈ [1, N]} (|B| = k ≤ N - 1),
      and p ≤ N, we have P·m + a ≡ a ≢ 0 (mod p²), so only primes ℓ > N
      can obstruct: ℓ² ∣ P·m + a.
    * Call m ∈ [1, X] BAD if ℓ² ∣ P·m + a for some a ∈ B and some prime
      ℓ > N. For fixed a, ℓ (note ℓ ∤ P): the condition fixes m mod ℓ²,
      so at most X/ℓ² + 1 values of m ≤ X are bad for that (a, ℓ).
      Also ℓ² ≤ P·X + N ≤ 2·P·X.
    * Σ_{ℓ > N} 1/ℓ² < Σ_{n > N} 1/n² < 1/N (telescoping: 1/n² < 1/(n(n-1))).
      Hence #bad < k·X/N + k·√(2PX) ≤ (N-1)·X/N + N·√(2PX) < X once
      X > 2·N⁴·P. Take X = 2·N⁴·P + 1: a good m ≤ X exists, and
      t = P·m ≤ P·(2·N⁴·P + 1) ≤ 3·N⁴·P² is N-admissible.
    * N ≤ 3 is done by hand: t = 1 works for N ≤ 2, t = 4 works for N = 3
      (fc already proves `minTranslation_squarefree_three`).

  Lemma order below: (A) telescoping prime-square sum bound → (B) count of
  m in one residue class mod ℓ² → (C) bad-m count < X → (D) existence of a
  good m → (E) squarefree preservation → main theorem.

  Mathlib names to confirm when elaborating (flagged CHECK below):
  `Nat.squarefree_iff_prime_squarefree` (Squarefree n ↔ ∀ p prime, ¬ p² ∣ n),
  `Nat.Prime`, `Finset.Nat` prime API, `Nat.count` / `Nat.card` for the
  π(x) ≤ x bound (here only the trivial π(x) ≤ x is needed).
-/
module

import Challenge

open Set Filter Finset

namespace Erdos675

/-- `P N = ∏_{p ≤ N} p²`, the sieving modulus. Every prime square dividing a
non-squarefree `a ≤ N` divides `P`. -/
noncomputable def primorialSq (N : ℕ) : ℕ :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), p ^ 2

/-- (A) Telescoping bound: the reciprocal squares of the primes above `N`
sum to less than `1 / N`. Proof: each prime term is a term of the sum over
all integers `n ∈ (N, M]`, and `1 / n² < 1 / (n * (n - 1))` telescopes to
`1 / N`. No Mertens / PNT input is needed — the crude integer comparison
suffices because `k ≤ N - 1` leaves room (see (C)). -/
lemma sum_inv_sq_prime_lt {N M : ℕ} (hN : 0 < N) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc (N + 1) M), (1 : ℚ) / p ^ 2 < 1 / N := by
  sorry

/-- (B) Counting in one residue class: at most `X / d + 1` integers
`m ∈ [1, X]` lie in a given class mod `d`. -/
lemma count_residue_class_le {d X : ℕ} (hd : 0 < d) (r : ℕ) :
    ((Finset.Icc 1 X).filter (fun m => m ≡ r [MOD d])).card ≤ X / d + 1 := by
  sorry

/-- (C) The sieve count: fewer than `X` values of `m ∈ [1, X]` are bad.
`m` is bad if some squarefree `a ∈ [1, N]` and some prime `ℓ > N` have
`ℓ² ∣ P * m + a`. Proof: for fixed `(a, ℓ)`, (B) gives at most `X / ℓ² + 1`
bad `m`; the `X / ℓ²` parts sum via (A) to `< k * X / N ≤ (N - 1) * X / N`,
and the `+1` parts number at most `k * √(2 * P * X)` since every obstructing
`ℓ` satisfies `ℓ² ≤ P * X + N ≤ 2 * P * X`. The total is `< X` once
`X > 2 * N⁴ * P`: `(N - 1) * X / N = X - X / N` and
`N * √(2 * P * X) < X / N` follows from `√X > N² * √(2 * P)`. -/
lemma bad_count_lt {N X : ℕ} (hN : 4 ≤ N) (hX : 2 * N ^ 4 * primorialSq N < X) :
    ((Finset.Icc 1 X).filter (fun m => ∃ a ∈ Finset.Icc 1 N, a.Squarefree ∧
      ∃ ℓ, ℓ.Prime ∧ N < ℓ ∧ ℓ ^ 2 ∣ primorialSq N * m + a)).card < X := by
  sorry

/-- (D) Existence of a good `m`: from (C), some `m ∈ [1, X]` is not bad,
with `X = 2 * N⁴ * P + 1`. -/
lemma exists_good_m {N : ℕ} (hN : 4 ≤ N) :
    ∃ m, 1 ≤ m ∧ m ≤ 2 * N ^ 4 * primorialSq N + 1 ∧
      ∀ a ∈ Finset.Icc 1 N, a.Squarefree → ∀ ℓ, ℓ.Prime → N < ℓ →
        ¬ ℓ ^ 2 ∣ primorialSq N * m + a := by
  sorry

/-- (E) Squarefree preservation. If every `p²` with `p ≤ N` prime divides `t`,
and no `ℓ²` with `ℓ > N` prime divides `a + t`, then `a` and `a + t` have
the same squarefree status. Proof via `Squarefree n ↔ ∀ p prime, ¬ p ^ 2 ∣ n`
(CHECK name: `Nat.squarefree_iff_prime_squarefree`):
for `p ≤ N`, `p² ∣ a ↔ p² ∣ a + t` since `p² ∣ t`; for `ℓ > N`,
`ℓ² ∤ a + t` by hypothesis, and `ℓ² ∤ a` since `a ≤ N < ℓ²`
(`ℓ > N ≥ 1` gives `ℓ² > N ≥ a ≥ 1`, so `ℓ² ∣ a` would force `a = 0`). -/
lemma squarefree_preserved {N a t : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    (ht : ∀ p, p.Prime → p ≤ N → p ^ 2 ∣ t)
    (hgood : ∀ ℓ, ℓ.Prime → N < ℓ → ¬ ℓ ^ 2 ∣ a + t) :
    Squarefree a ↔ Squarefree (a + t) := by
  sorry

/-- Small cases by hand: `t = 1` works for `N ≤ 2` (check `a = 1, 2`:
`1, 2, 3` are all squarefree); `t = 4` works for `N = 3` — this is fc's
already-proved `minTranslation_squarefree_three`. -/
lemma small_cases (N : ℕ) (hN : N ≤ 3) :
    ∃ t : ℕ, IsTranslation {m : ℕ | Squarefree m} N t := by
  sorry

/-- MAIN THEOREM (fc `erdos_675.variants.squarefree`): the squarefree numbers
have the translation property. For `N ≤ 3` use `small_cases`; for `N ≥ 4`
take `t = P * m` with `m` from (D): every `p²`, `p ≤ N`, divides `t`
(since `p² ∣ P`), and (E) gives the iff for each `a ∈ [1, N]` — the
non-squarefree `a` are handled because their squared prime factor is
`≤ N`, hence divides `t`, hence divides `a + t` too. -/
theorem erdos_675_variants_squarefree_proof :
    HasTranslationProperty {m : ℕ | Squarefree m} := by
  sorry

end Erdos675
