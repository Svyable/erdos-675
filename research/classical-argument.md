# The classical argument (Ho 2026, §4, proof of Prop. 1.3(i))

Source: Boon Suan Ho, "Squarefree translates and Erdős Problem 675",
https://boonsuan.github.io/erdos675_squarefree.pdf, Section 4.
Transcribed 2026-12-07 from the PDF text (read firsthand). Notation here
uses N for the paper's N; the paper's P = ∏_{p≤N} p².

## Setup

Let N ≥ 4, P = ∏_{p ≤ N} p², B = {squarefree a ∈ [1, N]}, k = |B| ≤ N − 1
(4 ∉ B). Look for t of the form t = P·m, m ≥ 1.

- Non-squarefree a ≤ N are automatic: if p² ∣ a then p ≤ N (a ≤ N), so
  p² ∣ P ∣ t, hence p² ∣ a + t.
- For a ∈ B and p ≤ N: P·m + a ≡ a ≢ 0 (mod p²). So only primes ℓ > N
  can obstruct.

## The count

Let X be a positive integer. Call m ∈ [1, X] bad if ℓ² ∣ P·m + a for some
a ∈ B and some prime ℓ > N. Such ℓ satisfies ℓ² ≤ P·X + N ≤ 2·P·X.

For fixed a and ℓ: since ℓ ∤ P, the condition ℓ² ∣ P·m + a fixes m
modulo ℓ², so it holds for at most X/ℓ² + 1 values of m ≤ X.

Since Σ_{ℓ>N} 1/ℓ² < Σ_{n>N} 1/n² < 1/N, the number of bad m is less than

    k·X·Σ_{ℓ>N} 1/ℓ² + k·√(2PX) ≤ k·X/N + N·√(2PX).

This is less than X once X > 2·N⁴·P. Taking X = 2·N⁴·P + 1 we find a
good m ≤ X, and then t = P·m ≤ P·(2·N⁴·P + 1) ≤ 3·N⁴·P² is N-admissible.

(The same count shows that, for fixed N, at least a proportion
1 − k/N − o(1) ≥ 1/N − o(1) of the m ≤ X give admissible translates
P·m as X → ∞.)

## Remarks

- No CRT is used: the only congruence input is that m mod ℓ² is fixed
  for each (a, ℓ) — i.e. counting in an arithmetic progression.
- The bound Σ_{ℓ>N} 1/ℓ² < 1/N is by comparison with the integer sum and
  telescoping; no prime number theory beyond π(x) ≤ x is needed.
- The paper notes Erdős's remark that "the sieve of Eratosthenes gives
  the translation property for the integers divisible by none of
  b₁ < b₂ < …, whenever the bᵢ are pairwise coprime and Σ 1/bᵢ < ∞";
  squarefree is the case {bᵢ} = {p²}. The general pairwise-coprime
  statement is fc `variants.brun` (with the stronger o(log log x)
  hypothesis there) and is OUT of scope for this scaffold.
- Small N: N ≤ 3 is by hand (t = 1 for N ≤ 2; t = 4 for N = 3, the value
  fc already proves in `minTranslation_squarefree_three`).
