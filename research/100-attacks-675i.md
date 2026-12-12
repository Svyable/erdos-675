# 100 attacks on Erdős #675(i): sums of two squares translation property

## Why this target (high value, comparatively low effort)

- **Novel unconditional resolution available:** Formal Conjectures marks
  `erdos_675.parts.i` as `research open`. A proof or disproof is a genuine
  resolution of a named Erdős part, not a registry variant.
- **Adjacent machinery already certified in this repo:** the squarefree
  variant `erdos_675.variants.squarefree` is proved on
  `readiness/erdos-675-packaging` (commit `7a9cecb`, draft PR #1, CI verify
  green, standard axioms). Its finite-window translation skeleton, residue
  counting, and reciprocal-square tail are the clone plan — never the proof
  status — for part (i).
- **Mathlib already has the characterization:** `Nat.eq_sq_add_sq_iff`
  (inert primes `q ≡ 3 [MOD 4]` occur with even exponent),
  `Nat.Prime.sq_add_sq`, and `Nat.sq_add_sq_mul`. No definition needs to be
  invented.
- **Constants may depend on `n`.** For each fixed window length the problem
  is a finite simultaneous condition; analytic inputs whose constants depend
  badly on `n` are acceptable. This is the low-effort lever.
- **Win condition:** a Lean proof of the exact fc statement below, or a Lean
  proof of its negation via one explicit window `n` with a certified proof
  that no `t ≥ 1` works. Finite computations, density heuristics, conditional
  sieve bounds, and translations for finitely many `n` are not wins.

## Exact target

From `FormalConjectures/ErdosProblems/675.lean` (upstream, checked
2026-12-11; definitions `IsTranslation` / `HasTranslationProperty` as in this
repo's `Challenge.lean`):

```lean
theorem erdos_675.parts.i :
    HasTranslationProperty {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2}
```

i.e. for every `n`, some `t ≥ 1` has, for all `1 ≤ a ≤ n`,
`a = x² + y²` for some `x y` iff `a + t = x'² + y'²` for some `x' y'`.
Note `0` is a sum of two squares but never occurs as `a` or `a + t` here.

## Repo and registry status (checked 2026-12-11)

- **Svyable repo:** `Svyable/erdos-675`. `main` is the Dec 8 scaffold
  (`39042da`, sorry TODOs, README says nothing proved). Draft PR #1
  (`readiness/erdos-675-packaging`, head `7a9cecb`) certifies only the
  squarefree variant: exact fc statement, Lean 4.35.0-rc2, exit 0,
  `#print axioms = [propext, Classical.choice, Quot.sound]`, zero sorry,
  comparator configured, CI verify green. It explicitly does **not** touch
  parts (i), (ii), (iii), or the Brun variant. Keep it draft; do not merge
  as a part-(i) claim.
- **Formal Conjectures:** parts (i) and (ii) `research open`; part (iii)
  `research solved` (Ho 2026, `exp(n^c)` lower bound, still `sorry`
  upstream); `variants.squarefree` and `variants.brun` `research solved`,
  still `sorry` upstream. No `formal_proof` link on any 675 declaration.
- **Palomar:** no entry for Erdős 675 (registry API search `Erdos 675`
  returned zero entries, 2026-12-11). Nothing to duplicate; a future entry
  must be created before any fc `formal_proof` link, and the click is
  Sven's.
- **Literature:** Erdős 1979 §5; Ho, *Squarefree translates and Erdős
  Problem 675* (2026) proves part (iii) and records the classical squarefree
  existence argument. No published resolution of part (i) found in this
  scout; re-verify before any novelty wording (item 96).

## Kill list (bridges that must not be re-tuned)

1. **Finite CRT alone.** Finitely many congruences cannot control inert
   primes `q > n` dividing `a + t` to an odd power. Same kill as the
   squarefree scan correction in this repo's README.
2. **Union bound over bad `m`.** For sums of two squares the bad event
   `q ‖ a + Pm` (`q ≡ 3 [MOD 4]`) has density `~1/q`; summed over `q` it
   diverges like `½ log log X`. Most shifts are bad for a given `a`; a
   lower-bound sieve / second moment is mandatory, not a bigger union bound.
3. **Prime constellation / Dickson.** Requiring each `a + t` (for `a` a sum
   of two squares) to be prime `≡ 1 [MOD 4]` is a prime `k`-tuple problem.
   Sums of two squares are weaker; do not strengthen into an open conjecture.
4. **`t` a square, `t = L²z²`, product identities alone.** `a + L²z²` and
   `a(1 + a w²)` are sums of three squares in general, not two. Any such
   ansatz must exhibit the second square explicitly or die.
5. **Dirichlet on one coordinate.** Making `1 + t` prime `≡ 1 [MOD 4]`
   says nothing about the other `~n / √(log n)` positive positions.
6. **Density alone.** `|A ∩ [1,n]| ~ C n / √(log n)` and shifted-window
   density heuristics give no prescribed-pattern existence.
7. **Profinite / local solution alone.** `t = 0` in `Ẑ` preserves every
   valuation; an integer `t ≥ 1` approximating it still faces large inert
   primes. Local solubility is a necessary check, not the theorem.
8. **Squarefree clone with status inherited.** The certified squarefree
   proof clones the skeleton (small-prime modulus + counting); its union
   bound does not transfer (kill 2). Clone inherits plan, never status.
9. **Parts (ii)/(iii)/Brun as substitutes.** Ho's growth bound, the Brun
   variant, and the prime-partition part are different statements; none
   discharges part (i).
10. **Finite-window computation as resolution.** Minimal translations for
    `n ≤ N₀`, however large, are data. A disproof needs one window plus a
    proof that every `t` fails.

## The 100 attacks

For each item return: exact statement, proof or smallest counterexample,
what remains. A timeout is neither. Do not redo the certified squarefree
variant or Ho's part (iii) as original work.

### 1–10 · Pin the target and the checker

1. Pin the exact fc statement and definitions byte-for-byte; record the
   upstream commit and declaration hashes as PR #1 did for squarefree.
2. Verify parts (i)/(ii) open, (iii)/squarefree/Brun solved-but-sorry
   upstream; record which parts have any Lean proof anywhere.
3. Implement an exact membership checker for `A = {x² + y²}` via
   `Nat.eq_sq_add_sq_iff`; cross-check against brute-force representation
   search for all `m ≤ 10⁵`.
4. Implement a translation verifier: given `n, t`, output the first
   mismatching `a` in each direction, or a certificate (representations
   for positive positions, an inert prime with odd exponent for negative
   positions).
5. Require the verifier to reject: a shift matching only positive
   positions, only negative positions, and only `a ≤ n - 1`.
6. Compute minimal translations `T_A(n)` for `n` as large as feasible;
   tabulate `log T_A(n) / n` and the factorization of each minimizer.
7. Check whether every computed minimizer is divisible by
   `∏_{q ≤ n, q ≡ 3 (4)} q^{e_q + 1}`; record the first exception, if any.
8. Certify the checker has no false negatives: membership decided by
   factorization only, representations exhibited, never hash-trusted.
9. Pin Mathlib lemma names at the repo toolchain (`Nat.eq_sq_add_sq_iff`,
   `Nat.Prime.sq_add_sq`, `Nat.sq_add_sq_mul`, Gaussian-integer norm API).
10. Demand a window/shift/certificate triple for any claimed translation
    and a window/obstruction certificate for any claimed disproof.

### 11–20 · Small inert primes are free; isolate the real obstruction

11. Prove: if `v_q(t) > v_q(a)` then `v_q(a + t) = v_q(a)`; hence a shift
    divisible by `q^{E_q+1}` for every inert `q ≤ n` (where
    `E_q = max_{a ≤ n} v_q(a)`) preserves all small-inert valuations.
12. Conclude the whole problem reduces to: find `m ≥ 1` such that for every
    sum-of-two-squares `a ≤ n`, `a + Pm` has no inert prime `q > n` with
    odd exponent, where `P = ∏ q^{E_q+1}`. Negative positions are automatic.
13. Show the reduction is sharp: exhibit `n, a, t` where one small inert
    valuation flips and the pattern breaks.
14. Bound `log P`: show `log P = (½ + o(1)) n` would follow from PNT in
    arithmetic progressions; record what elementary bound suffices.
15. Prove any valid shift for window `n` either is divisible by the full
    small-inert modulus or is obstructed at a named small inert prime;
    quantify the alternative.
16. Analyze `v_q(t)` for inert `q ≤ n` using `a = q^{2j}` and
    `a = q^{2j+1}` in the window: prove `v_q(t)` is even or exceeds the
    window exponent range, or exhibit the compensating obstruction.
17. Derive the best unconditional lower bound on `T_A(n)` from item 16;
    compare with the computed minimizers from item 6.
18. Separate the obstruction primes into `n < q ≤ √(a + t)` (can occur to
    odd power ≥ 1) and `q > √(a + t)` (exponent exactly 1 if dividing).
19. Show exponent `≥ 3` obstructions are union-boundable
    (`Σ_{q > n} q^{-3}` converges) and isolate exponent exactly 1 as the
    sole sieve difficulty.
20. State the narrowest remaining lemma after items 11–19, with all
    quantifiers and the exact dependence on `n`.

### 21–30 · The sieve lower bound (main positive route)

21. Formulate the counting problem: count `m ≤ X` with `a + Pm ∈ A` for
    all `a ∈ A ∩ [1, n]`; predict the count `≫_n X / (log X)^{k/2}`,
    `k = |A ∩ [1,n]|`, via local densities at inert primes.
22. Compute the singular series / local density at each inert prime `q`
    for the simultaneous condition; verify positivity at every `q`.
23. Check local solubility at split primes and at `2`: exhibit, for each
    prime power modulus, a residue class for `m` making every `a + Pm`
    locally a sum of two squares.
24. Identify the weakest published sieve theorem that gives the lower
    bound: fundamental lemma for linear forms with sieve dimension `k/2`,
    Selberg sieve in `ℤ[i]`, or a Bombieri–Vinogradov-type result for
    Gaussian integers. Record exact hypotheses.
25. Verify the chosen theorem's level of distribution exceeds what the
    `k` simultaneous linear forms `a + Pm` need, with `k` growing like
    `n / √(log n)` but `n` fixed before `X → ∞`.
26. Truncated inclusion–exclusion: approximate `1_A` by a Möbius sum over
    inert primes `q ≤ z` with `q ‖ ·` excluded; bound the truncation error
    in mean square over `m ≤ X`.
27. Second-moment route: compute `Σ_{m ≤ X} ∏_{a} f(a + Pm)` for the
    multiplicative approximant `f` via Euler products; show the main term
    dominates for `X` large in terms of `n`.
28. Entropy-compression / Lovász Local Lemma test: dependency degree of
    bad events `q ‖ a + Pm`; prove it fails or succeeds with exact numbers.
29. Compare sieve dimension `k/2` against the squarefree clone's dimension
    `k`; pinpoint where PR #1's union bound breaks and what replaces it.
30. Extract an explicit `X(n)` (any bound, however large) such that a good
    `m ≤ X(n)` exists, conditional only on the named sieve input from
    item 24; label the conditionality exactly.

### 31–40 · Gaussian-integer formulation

31. Restate: `a + t ∈ A` iff `a + t = N(β_a)` for some `β_a ∈ ℤ[i]`;
    the problem is simultaneous norm values with prescribed differences
    `N(β_a) - N(β_1) = a - 1`.
32. Count tuples `(β_a)` in a disk of radius `R` with those norm
    differences; compare the count with the predicted `t`-count and the
    multiplicity of representations.
33. Fixed-offset test: if `β_a = β + δ_a` with fixed `δ_a`, derive the
    linear constraints on `β`; prove at most two independent offsets can
    be prescribed this way. Kill or repair.
34. CRT in `ℤ[i]`: impose `β_a ≡ α_a (mod M)` where `N(α_a) = a`; compute
    `N(β_a) - a` modulo `M` and `M²`; find what common `t` congruences
    this forces.
35. Hasse norm check: `t + a` is a norm from `ℚ(i)` iff inert exponents
    are even — confirm no extra local condition at split primes or `2`
    is being smuggled in.
36. S-unit formulation: `t + a = s_a² b_a` with `b_a` composed of split
    primes; determine whether finitely many `b_a` patterns suffice via
    CRT on exponents, or whether `b_a` must grow with `t`.
37. Circle-method audit: system `t + a = x_a² + y_a²`, `2k + 1` variables,
    `k` equations; check Birch-type thresholds for diagonal quadratic
    systems and whether the singular series is positive.
38. Geometry-of-numbers route: lattice points on the norm-difference
    variety; bound the least solution via Minkowski-type arguments with
    `n`-dependent constants.
39. Parametrization hunt: families `t = N(γ) - 1`, `t = u² - v²`,
    `t = (Mz)² - 1` — for each, prove which positions become automatic
    and which remain, or kill with a counterexample window.
40. Identify the exact Gaussian-integer lemma whose proof would replace
    the sieve input of item 24, stated without analytic machinery.

### 41–50 · Algebraic identities and simultaneous squares

41. Product identity audit: `t = a·u_a` with `u_a ∈ A` for all positive
    `a` simultaneously; prove or kill `t = L·T`, `L = lcm(A ∩ [1,n])`,
    reducing to `1 + (L/a)T ∈ A` for all `a`.
42. Simultaneous square values: `1 + c_a T = r_a²` for the finite set
    `c_a = L/a`; determine for which windows this system has solutions
    (Pell-type intersection of quadrics).
43. Weaken squares to sums of two squares in item 42; check whether
    `1 + c_a T ∈ A` for all `a` is a finite local condition plus sieve,
    i.e. strictly easier than the original.
44. Representation-scaling ansatz `t = a(k_a² - 1)`; characterize windows
    where a common `t` exists and compare with computed minimizers.
45. Brahmagupta–Fibonacci: if `t ∈ A` and `a ∈ A`, when is `a + t ∈ A`?
    Find the exact extra condition on representations; test whether
    choosing representations with a common Gaussian factor forces it.
46. Common-factor construction: `γ` divisible in `ℤ[i]` by every `α_a`
    with `N(α_a) = a`; compute `a + N(γ)` factorization and the remaining
    bracket condition `1 + N(γ)/a ∈ A`.
47. Choose `γ = Lζ`: reduce item 46 to `1 + (L²/a) N(ζ) ∈ A` for all
    positive `a`; determine whether `ζ` can be chosen by CRT/sieve with
    fewer conditions than the original problem.
48. Three-squares trap audit: list every ansatz giving `a + t` as a sum
    of three squares; for each, state the extra condition collapsing it
    to two, or kill it.
49. Polynomial identity search: polynomials `t(z)` such that `a + t(z)`
    is a sum of two squares of polynomials for each positive `a`
    simultaneously; prove impossibility beyond trivial families or exhibit one.
50. Record the strongest purely algebraic partial result (e.g. windows
    where all positive positions are squares) with exact scope.

### 51–60 · The negative route: finite obstruction hunt

51. For a candidate window `n`, formulate "no shift works" as a covering
    statement over `t`; identify what finite certificate could prove it.
52. Residue-class covering: modulo `M = ∏_{q ≤ n} q^{E_q+1}`, determine
    which classes of `t` are already obstructed at small inert primes.
53. For unobstructed classes, find a position `a` and a large inert prime
    `q` forced to divide `a + t` to the first power — or prove no such
    forcing exists for that class.
54. Density obstruction test: shifted window `[t+1, t+n]` must contain
    exactly the prescribed pattern; compare pattern density with
    sums-of-two-squares density in short intervals for large `t`.
55. Autocorrelation: `Σ_{a ≤ n} |1_A(a+t) - 1_A(a)| = 0` — derive
    constraints on `t` from known autocorrelation estimates for `1_A`.
56. Small-window exhaustive search for a window with no shift up to a
    proven bound on minimal `t`; state the bound that would make the
    search a disproof.
57. Prime-position forcing: positions `a = q` (inert prime, negative) and
    `a = p` (split prime, positive) in one window; derive joint
    constraints on `v_q(t)` and `p + t`.
58. Use two windows `n < n'` with the same shift: monotonicity constraints
    on minimal translations; test against computed data.
59. Show whether a disproof for one window propagates to larger windows
    or is isolated; pin the exact quantifier structure of `¬ parts.i`.
60. State the narrowest finite-obstruction lemma that would disprove
    part (i), with the certificate format a Lean proof would consume.

### 61–70 · Clone the certified squarefree proof honestly

61. Diff the squarefree proof (PR #1) against part (i) lemma by lemma:
    which lemmas transfer verbatim (residue counts, reciprocal tails),
    which break (union bound), which need parity-exponent analogues.
62. Parity-exponent counting: count `m ≤ X` with `q^{2j+1} ‖ a + Pm` for
    fixed inert `q > n`, `j ≥ 1`; bound the total over `q, j`.
63. Exponent-one counting: count `m ≤ X` with `q ‖ a + Pm`; show the union
    over `q` is `~ (½ log log X) X` and therefore useless as an upper
    bound on bad `m` — formalize the kill.
64. Replace the union bound by a lower-bound sieve statement with exact
    hypotheses; check it against Mathlib's sieve API (`Mathlib.NumberTheory.SelbergSieve` or current name) for reusable pieces.
65. Import audit: what analytic inputs exist in Mathlib (PNT, Dirichlet,
    character sums, Gaussian integers) versus what must be proved or
    cited as a named external theorem with a Lean-checkable statement.
66. If an external sieve theorem is imported as a hypothesis, state the
    resulting conditional theorem exactly and label it conditional —
    never as part (i) solved.
67. Formalize the reduction of item 12 in Lean (small primes automatic,
    exponent ≥ 3 union bound) as a standalone lemma with standard axioms.
68. Formalize the local-density computation of item 22 for one inert
    prime as a Lean-checked finite statement.
69. Build the Lean checker of items 3–5 and certify computed minimizers
    for the largest feasible `n` as `decide`-free kernel-checked facts.
70. Package items 67–69 as a draft PR on this repo, exact labels:
    reduction + data, part (i) still open.

### 71–80 · Construction search and data

71. Search for shifts for windows beyond the computed minimizers using the
    modulus `P` of item 11 and sieving `m` by inert primes up to a bound;
    report the first good `m` per window with certificates.
72. Compare found shifts against `exp(Cn)` predictions; fit `C` and test
    the lower-bound mechanism of item 17.
73. Seed search from highly divisible `t` (small-inert modulus times a
    square, times a split-prime product); compare hit rates at equal cost.
74. Mutate a working shift for window `n` to window `n+1`: which positions
    break, and is the break always at a large inert prime?
75. Record, for each found shift, the largest inert prime dividing any
    `a + t` to an odd power (should be none) and the largest inert prime
    dividing any `a + t` at all; look for structure.
76. Test whether good shifts are exactly the `m` avoiding a thin set of
    residue classes modulo inert primes `q ≤ X^θ` for some `θ`; measure
    the sieve dimension empirically.
77. Negative control: run the same search for a random set of the same
    density as `A`; confirm the method does not "find" shifts there.
78. Positive control: run the search for the squarefree set and recover
    translations consistent with the certified proof's bound.
79. Publish data + verifier as a reproducible script in this repo; every
    claimed shift independently rechecked by factorization.
80. State what the data would need to show to kill the sieve route
    (e.g. good-shift density decaying faster than `(log X)^{-k/2}`).

### 81–90 · Bridges to neighboring problems

81. Part (ii) bridge: does a part-(i) construction give a prime partition
    `P ⊔ Q` with `composedOf P` having the translation property, or vice
    versa? State the exact implication or kill it.
82. Brun variant bridge: the Brun-sieve translation theorem for
    `b ∤ n` sets — identify the sieve-dimension analogue for inert-prime
    parity and whether Brun's fundamental lemma suffices.
83. Squarefree bridge: sums of two squares versus squarefree numbers —
    compare local densities (`½` vs `1` sieve dimension per position) and
    minimal-translation growth.
84. Erdős #1103/#1109 bridge: squarefree pairwise sums use the same
    inert-prime parity; check whether balanced-sifting choices there
    transfer to shift construction here.
85. Erdős #677 bridge: prime-power transport / owner arguments for LCM
    collisions versus inert-prime exponent ownership in `a + t`; state
    one exact transport lemma or kill the analogy.
86. Sidon / anchored-window bridge: location-sensitive counts versus
    translation-invariant density tests; identify which tests here are
    blind to the prescribed pattern.
87. Gaussian prime constellation bridge: prescribed pattern positions as
    norm values; compare with Maynard–Tao-type results for Gaussian
    primes and record why sums of two squares should be easier.
88. Hardy–Littlewood singular series for shifted sums of two squares:
    locate the exact published theorem (Titchmarsh divisor problem,
    shifted convolution) and its hypotheses.
89. Abc / powerful-number bridge: exponent parity conditions and
    `rad`-type bounds; prove relevance or kill.
90. Name the one bridge whose exact lemma would most shorten the proof,
    with hypotheses crossed versus still owed.

### 91–100 · Land one result, not a dashboard

91. Rank all routes by infinite classes removed: full part (i), reduction
    lemma, conditional sieve theorem, finite data, disproof certificate.
92. Pick a positive control each proposed proof must accept (squarefree
    variant, small windows with known shifts).
93. Pick a false-but-plausible statement each verifier must reject
    (finite CRT sufficiency, union-bound sufficiency, square-shift ansatz).
94. Track killed mechanisms (kill list above) separately from tested
    instances; every failed attempt leaves a named constraint.
95. Independent checker reproduces the strongest exact claim (reduction
    lemma or data) with different code.
96. Novelty audit before any claim: erdosproblems.com/675 and forum, Ho
    2026, fc file history, Palomar registry, GitHub Lean search for
    `erdos_675.parts.i`.
97. Formalize the item-12 reduction first if it removes proof risk
    downstream; exact fc statement match, standard axioms, zero sorry.
98. Produce the shortest standalone certificate for the strongest new
    proved statement (reduction, lower bound, or conditional theorem).
99. If part (i) remains open, point to the one obligation that closes it:
    the named sieve lower bound of item 24/30 with exact quantifiers.
100. Ship one synthesis PR only after exact theorem, replay, and scope
     agree. No victory label for a conditional, finite, or cloned result;
     Palomar submission and any fc upstream PR remain Sven's clicks.

## Full prompt (copy-paste for a burner)

> Attack Erdős #675(i): prove or disprove
> `HasTranslationProperty {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2}` exactly
> as stated in Formal Conjectures `FormalConjectures/ErdosProblems/675.lean`
> (`erdos_675.parts.i`, research open). Repo: `Svyable/erdos-675`; draft
> PR #1 (head `7a9cecb`) certifies only the squarefree variant — clone its
> skeleton, inherit none of its status. Palomar: no 675 entry exists
> (checked 2026-12-11); do not submit anything, do not open upstream PRs.
> Win = Lean proof of the exact statement or of its negation via one
> certified finite obstruction, exit 0, standard axioms
> (`propext`, `Classical.choice`, `Quot.sound`), zero sorry. Known
> reduction: shifts divisible by `q^{E_q+1}` for all inert `q ≤ n`
> preserve small-inert valuations, so only inert primes `q > n` with odd
> exponent in `a + t` (positive positions `a`) obstruct; exponent ≥ 3 is
> union-boundable, exponent exactly 1 needs a lower-bound sieve
> (dimension `k/2`, `k = |A ∩ [1,n]|`), because the bad-event density
> `Σ_q 1/q` diverges. Kill list: finite CRT alone, union bound, prime
> constellation/Dickson strengthening, square-shift and product-identity
> ansätze without an exhibited second square, single-coordinate Dirichlet,
> density alone, profinite local solution alone, inherited squarefree
> status, parts (ii)/(iii)/Brun substitution, finite computation as
> resolution. Work the 100 attacks in
> `research/100-attacks-675i.md` in ranked order; for each return exact
> statement, proof or smallest counterexample, and what remains. A timeout
> is neither. Label every result proved / conditional / computational /
> written; a conditional sieve theorem is internal research, not a
> resolution. Ship PRs on `Svyable/erdos-675` only; merge green exact-head
> work in Sven's repos under the tap rule; Palomar and upstream clicks are
> Sven's.
