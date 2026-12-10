module
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Cast.Order.Field
open Finset
@[expose] public section

namespace Erdos675Core
private lemma prime_not_dvd_factorial {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    push Not
    exact ⟨fun h => (not_le_of_gt hk) (Nat.le_of_dvd (Nat.succ_pos _) h),
      ih (by omega)⟩

private lemma card_bad (P a d X : ℕ) (_hd : 0 < d) (hc : d.Coprime P) :
    ((range X).filter (fun m => d ∣ P * (m+1) + a)).card ≤ X / d + 1 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := (range X).filter (fun m => d ∣ P * (m+1) + a))
    (t := range (X / d + 1)) (fun m => m / d) ?_ ?_
  · simpa using h
  · intro m hm
    simp only [coe_filter, coe_range, Set.mem_ofPred_eq] at hm ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hm.1)))
  · intro m hm l hl heq
    simp only [coe_filter, Set.mem_ofPred_eq] at hm hl
    have H := hm.2.modEq_zero_nat.trans hl.2.modEq_zero_nat.symm
    have H' := Nat.ModEq.add_right_cancel' a H
    have H'' := Nat.ModEq.cancel_left_of_coprime hc H'
    have H''' := Nat.ModEq.add_right_cancel' 1 H''
    change m % d = l % d at H'''
    have h1 := Nat.mod_add_div m d
    have h2 := Nat.mod_add_div l d
    change m / d = l / d at heq
    rw [heq, H'''] at h1
    exact h1.symm.trans h2

private lemma tail_inv_sq (K Q : ℕ) (hK : 0 < K) :
    (∑ i ∈ range Q, (1 : ℚ) / ((K+i+1 : ℕ) : ℚ)^2) ≤ 1 / (K : ℚ) := by
  calc
    _ ≤ ∑ i ∈ range Q, ((1 : ℚ) / ((K+i : ℕ) : ℚ) - 1 / ((K+i+1 : ℕ) : ℚ)) := by
      apply sum_le_sum
      intro i hi
      push_cast
      have h : (0 : ℚ) < (K : ℚ) + i := by positivity
      have h' : (0 : ℚ) < (K : ℚ) + i + 1 := by positivity
      field_simp
      nlinarith
    _ = (1 : ℚ) / (K : ℚ) - 1 / ((K+Q : ℕ) : ℚ) := by
      have h := sum_range_sub (fun i : ℕ => -(1 : ℚ) / ((K+i : ℕ) : ℚ)) Q
      simp only [Nat.add_zero, neg_div] at h
      convert h using 1
      · apply sum_congr rfl
        intro i hi
        rw [← Nat.add_assoc]
        ring
      · ring
    _ ≤ _ := sub_le_self _ (by positivity)


private lemma sieve (w : ℕ) (hw : 0 < w) :
    ∃ t : ℕ, 0 < t ∧
      (∀ p : ℕ, p.Prime → p ≤ 2*w → p*p ∣ t) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ w → ∀ p : ℕ, p.Prime → 2*w < p → ¬ p*p ∣ a+t := by
  classical
  let K := 2*w
  let P := K.factorial ^ 2
  let Q := 4*w*P+w+1
  let X := 4*w*Q
  have hK : 0 < K := by dsimp [K]; omega
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hbound : P*X+w < Q*Q := by
    have h : w ≤ Q*w := by simpa using Nat.mul_le_mul_right w (show 1 ≤ Q by omega)
    calc
      P*X+w ≤ P*X+Q*w := Nat.add_le_add_left h _
      _ < P*X+Q*w+Q := by omega
      _ = Q*Q := by dsimp [X,Q]; ring
  let bad (a i : ℕ) : Finset ℕ :=
    if (K+i+1).Prime then (range X).filter (fun m => (K+i+1)^2 ∣ P*(m+1)+(a+1)) else ∅
  have hb (a i : ℕ) :
      ((bad a i).card : ℚ) ≤ (X : ℚ) / ((K+i+1 : ℕ) : ℚ)^2 + 1 := by
    dsimp [bad]
    split
    next hp =>
      have hc : ((K+i+1)^2).Coprime P := by
        apply Nat.Coprime.pow
        exact (Nat.Prime.coprime_iff_not_dvd hp).2 (prime_not_dvd_factorial hp K (by omega))
      have h := card_bad P (a+1) ((K+i+1)^2) X (by positivity) hc
      calc
        _ ≤ ((X / ((K+i+1)^2) : ℕ) : ℚ) + 1 := by exact_mod_cast h
        _ ≤ _ := by
          have h' := (Nat.cast_div_le (α := ℚ) (m := X) (n := (K+i+1)^2))
          exact add_le_add_left (by exact_mod_cast h' : ((X / ((K+i+1)^2) : ℕ) : ℚ) ≤ (X : ℚ) / ((K+i+1 : ℕ) : ℚ)^2) 1
    next h => simp; positivity
  have hs (a : ℕ) : (∑ i ∈ range Q, ((bad a i).card : ℚ)) ≤ (X : ℚ) / K + Q := by
    calc
      _ ≤ ∑ i ∈ range Q, ((X : ℚ) / ((K+i+1 : ℕ) : ℚ)^2 + 1) := sum_le_sum (fun i _ => hb a i)
      _ = (X : ℚ) * (∑ i ∈ range Q, (1 : ℚ) / ((K+i+1 : ℕ) : ℚ)^2) + Q := by
        rw [sum_add_distrib, mul_sum]
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
        congr 1
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (tail_inv_sq K Q hK) (show (0 : ℚ) ≤ X by positivity)
        rw [div_eq_mul_inv (X : ℚ), ← one_div]
        exact add_le_add_left hh _
  let U := (range w).biUnion (fun a => (range Q).biUnion (bad a))
  have hU : (U.card : ℚ) ≤ (w : ℚ) * ((X : ℚ) / K + Q) := by
    calc
      _ ≤ ∑ a ∈ range w, (((range Q).biUnion (bad a)).card : ℚ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := range w) (t := fun a => (range Q).biUnion (bad a)))
      _ ≤ ∑ a ∈ range w, (∑ i ∈ range Q, ((bad a i).card : ℚ)) := by
        apply sum_le_sum
        intro a ha
        exact_mod_cast (Finset.card_biUnion_le (s := range Q) (t := bad a))
      _ ≤ ∑ a ∈ range w, ((X : ℚ) / K + Q) := sum_le_sum (fun a _ => hs a)
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have hlt : U.card < X := by
    have hcalc : (w : ℚ) * ((X : ℚ) / K + Q) < X := by
      dsimp [X,K]
      push_cast
      have hw' : (0 : ℚ) < w := by exact_mod_cast hw
      have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
      field_simp
      nlinarith [mul_pos hw' (mul_pos hw' hQ')]
    exact_mod_cast (lt_of_le_of_lt hU hcalc)
  have hex : ∃ m ∈ range X, m ∉ U := by
    by_contra! h
    have hh := card_le_card (show range X ⊆ U from h)
    simp only [card_range] at hh
    omega
  obtain ⟨m, hm, hmU⟩ := hex
  refine ⟨P*(m+1), by positivity, ?_, ?_⟩
  · intro p hp hpK
    obtain ⟨c,hc⟩ := Nat.dvd_factorial hp.pos hpK
    refine dvd_mul_of_dvd_left ?_ _
    refine ⟨c^2, ?_⟩
    dsimp [P]
    rw [hc]
    ring
  · intro a ha haw p hp hpK hd
    have hpos : 0 < a+P*(m+1) := by positivity
    have hpp := Nat.le_of_dvd hpos hd
    have hmX : m+1 ≤ X := by simpa using mem_range.mp hm
    have hle : a+P*(m+1) ≤ P*X+w := by
      have hh := Nat.mul_le_mul_left P hmX
      omega
    have hpQ : p < Q := by
      by_contra! hn
      have hh := Nat.mul_le_mul hn hn
      omega
    let i := p-K-1
    have hi : K+i+1 = p := by dsimp [i]; omega
    apply hmU
    apply mem_biUnion.mpr
    refine ⟨a-1, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by dsimp [i]; omega), ?_⟩
    simp only [bad, hi, hp, ite_true, mem_filter]
    refine ⟨hm, ?_⟩
    have he : a - 1 + 1 = a := by omega
    rw [he, add_comm]
    simpa only [pow_two] using hd


/-- Elementary sieve argument for the squarefree translation property.
Source: Boon Suan Ho, A squarefree lower bound for Erdős Problem 675,
Proposition 1.1, pp. 1–2 (https://boonsuan.github.io/erdos675_squarefree.pdf).
We enlarge the finite sieving cutoff and use a finite union bound, avoiding
the infinite-product estimate. This is classical formalization. -/
theorem squarefree_translation :
    ∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
      (Squarefree a ↔ Squarefree (a + t)) := by
  intro n
  obtain ⟨t,ht,hsmall,hlarge⟩ := sieve (n+1) (by omega)
  refine ⟨t,ht,?_⟩
  intro a ha han
  change Squarefree a ↔ Squarefree (a+t)
  rw [Nat.squarefree_iff_prime_squarefree, Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp
    by_cases hle : p ≤ 2*(n+1)
    · exact fun hd => h p hp ((Nat.dvd_add_iff_left (hsmall p hp hle)).2 hd)
    · exact hlarge a ha (by omega) p hp (by omega)
  · intro h p hp hd
    have hp' : p ≤ a := by
      have hh := Nat.le_of_dvd (show 0 < a by omega) hd
      nlinarith [hp.pos]
    exact h p hp ((Nat.dvd_add_iff_left (hsmall p hp (by omega))).1 hd)

#print axioms squarefree_translation
end Erdos675Core
