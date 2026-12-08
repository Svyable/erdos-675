/-
  Erdős 675 — Challenge (expansion scan, 2026-12-07; NOT a repo, no PR).

  Target: `erdos_675.variants.squarefree` from
  FormalConjectures/ErdosProblems/675.lean (fc clone, base commit 599cfdfc;
  re-verified live against upstream google-deepmind/formal-conjectures on
  2026-12-07: still `sorry`, statement unchanged; latest commit touching
  675.lean is b6939a3a, which only proved the `minTranslation_squarefree_three`
  test lemma).

  Definitions copied verbatim from fc 675.lean. The statement is a
  sorry-marked TODO; the proof lives in Solution.lean.

  Status on erdosproblems.com/675 (read firsthand 2026-12-07):
  "Elementary sieve theory implies that the set of squarefree numbers has
  the translation property." Research solved.
-/
module

import Mathlib

open Set Filter

namespace Erdos675

/-- `IsTranslation A n t` says that `t ≥ 1` and, for all `1 ≤ a ≤ n`, `a ∈ A` if and
only if `a + t ∈ A`. Copied from fc 675.lean. -/
def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

/-- A set `A ⊆ ℕ` has the translation property if, for every `n`, there is an
integer `t_n ≥ 1` such that, for all `1 ≤ a ≤ n`, `a ∈ A` if and only if
`a + t_n ∈ A`. Copied from fc 675.lean. -/
def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

/-- TARGET: fc `erdos_675.variants.squarefree` (fc: category research solved,
AMS 11 — the `category` attribute is fc-specific and is NOT used here). -/
theorem erdos_675_variants_squarefree :
    HasTranslationProperty {m : ℕ | Squarefree m} := by
  sorry

end Erdos675
