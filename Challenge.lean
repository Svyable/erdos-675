/-
Exact declaration and definitions from google-deepmind/formal-conjectures
e45e0484418a66ec3bf9a9abcf36a5aa40fd7268, FormalConjectures/ErdosProblems/675.lean.
The source's category attribute is repository-specific and not imported here.
Both comparison modules use the verified proof of the unfolded proposition.
-/
module

public import Erdos675

@[expose] public section

namespace Erdos675

def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} := by
  exact Erdos675Core.squarefree_translation

#print axioms erdos_675.variants.squarefree

end Erdos675
