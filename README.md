# Erdős 675 — squarefree translation property

**Label: unconditional classical formalization — not novel mathematics,
not a novel resolution, not conditional, not a reduction.**

Proved in Lean (main CI green, standard axioms only, zero sorry in the
solution path): the exact formal-conjectures variant
`Erdos675.erdos_675.variants.squarefree :
HasTranslationProperty {m : ℕ | Squarefree m}`
(definitions/declaration pinned in `Challenge.lean`/`comparator.json`;
proof in `Erdos675.lean`, wrapper in `Solution.lean`).

Not claimed: parts (i) sums of two squares, (ii), (iii) growth bound,
or the Brun variant. Part (i) remains the open research target; see
`research/100-attacks-675i.md` (clone inherits the plan, never the
proof status).

Registry: no Palomar entry for Erdős 675 was found in the 2026-12-11
registry search recorded in `research/100-attacks-675i.md`.
Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.
License: `formalization.yaml` records Apache-2.0 for this package;
no separate top-level `LICENSE` file is present in this repository.

---

## Historical scaffold notes (superseded)

The notes below date from the Dec 7 expansion scan, before the
squarefree proof landed. Statements there such as "nothing proved
yet" and the old Palomar-entry note are superseded by the label above.


## Verdict: SCAFFOLDED (nothing proved yet)

- **Exact fc variant confirmed firsthand (live, 2026-12-07):**
  `erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m}`
  in `FormalConjectures/ErdosProblems/675.lean` — still `sorry` upstream
  (verified via `gh api`, content sha `ba8bc1f2…`; latest commit touching the
  file is `b6939a3a`, which only proved the `minTranslation_squarefree_three`
  test lemma). The local fc clone (`fc-1168-port`, base `599cfdfc`) matches.
  Statement matches erdosproblems.com/675: "Elementary sieve theory implies
  that the set of squarefree numbers has the translation property."
- **NOT the target:** `parts.iii` (the `exp(n^c)` growth of the minimal
  translation — Ho 2026 proves it, but formalizing it needs Nunes's bound)
  and `variants.brun` (Brun's sieve is missing from Mathlib). Both still
  `sorry` upstream and out of scope here.
- **Novelty: NONE — formalization of a known classical result.** The
  translation property of the squarefree numbers is classical elementary
  sieve theory, recorded e.g. in Ho, "Squarefree translates and Erdős
  Problem 675" (Oct 2026, §4, Prop. 1.3(i)). Label it as such in any PR;
  no new theorem is claimed. Prior art checked: erdosproblems.com/675,
  Ho's paper (read firsthand), the erdosproblems forum thread (Ho's lower
  bound is about parts.iii, not existence), and the fc file itself. No
  Palomar entry for erdos_675 exists on record (checked 2026-12-07) — one
  must be created before a fc PR, per fc AGENTS.md (`research solved`
  needs a `formal_proof` Palomar link).

## Correction to the scan entry

The scan said: "choose t divisible by p² for all p ≤ n (CRT) … choose the
remaining factor by CRT to avoid introducing new squared prime factors."
**That is wrong.** A finite CRT can only exclude finitely many primes, but
a prime ℓ > n with ℓ² ∣ a + t is possible for unboundedly many ℓ, so no
finite CRT closes the argument. The classical proof is a **counting /
sieve argument** (Ho §4): with P = ∏_{p≤N} p², look for t = P·m; the
non-squarefree a ≤ N are automatic (their squared prime factor is ≤ N,
hence divides P, hence divides a + t); for squarefree a, only ℓ > N can
obstruct, and a count shows most m ≤ X work. The first lemma is therefore
the **bad-m counting lemma (C)**, preceded by the telescoping
prime-reciprocal-square bound (A) — not a "CRT construction lemma".
No CRT is used anywhere. (The scan's "(b)" labels for parts.iii/brun were
correct.)

## Proof plan (Solution.lean, lemmas (A)–(E), all sorry TODOs)

- (A) `sum_inv_sq_prime_lt`: Σ_{N<ℓ≤M prime} 1/ℓ² < 1/N, by comparison
  with Σ_{n>N} 1/n² < 1/N (telescoping 1/n² < 1/(n(n−1))). No PNT/Mertens.
- (B) `count_residue_class_le`: ≤ X/d + 1 integers m ∈ [1,X] in one class mod d.
- (C) `bad_count_lt`: #bad m < X for X > 2N⁴P. Bad = ∃ squarefree a ∈ [1,N],
  ∃ prime ℓ > N, ℓ² ∣ P·m + a. Bound: k·X/N + k·√(2PX), k = |B| ≤ N−1.
- (D) `exists_good_m`: some m ≤ 2N⁴P + 1 is good.
- (E) `squarefree_preserved`: with t divisible by all p² (p ≤ N) and no
  ℓ² (ℓ > N) dividing a + t, Squarefree a ↔ Squarefree (a + t).
- Small N ≤ 3 by hand (t = 1 for N ≤ 2; t = 4 for N = 3, already proved in fc).
- Main: t = P·m from (D) + (E). Bound falls out: t ≤ 3N⁴P².

## Files

- `Challenge.lean` — exact fc statement + copied defs (`IsTranslation`,
  `HasTranslationProperty`), sorry TODO.
- `Solution.lean` — lemma chain (A)–(E) + main theorem, sorry TODOs with
  full proof sketches in comments.
- `formalization.yaml` — draft (proof_status: scaffold-only).
- `lakefile.toml`, `lean-toolchain` — v4.35.0-rc2, Mathlib rev v4.35.0-rc2
  (same as the erdos-1168 Palomar package).
- `research/classical-argument.md` — Ho §4 argument, transcribed.

## Build status

**Not Lean-checked.** Two local build attempts on 2026-12-07/08, both killed by
cell load with no verdict — NOT by errors:

1. `lake build Challenge` in this dir (25 min timeout; Mathlib oleans reused
   via symlinked `.lake/packages` from the erdos-1168 package, same toolchain
   rc2 / same Mathlib rev): the Lean process elaborating `Challenge.lean`
   got only ~21s CPU in 17+ min elapsed (load avg 14–24, ~15 concurrent Lean
   jobs from sibling agents) and was killed by `timeout` before producing
   an olean.
2. Minimal-import statement check (`lake env lean /tmp/check_675_stmt.lean`,
   15 min timeout, only the three Mathlib modules the statements need):
   same starvation (~13s CPU in 15 min), killed by `timeout` (exit 124).
   One real finding from attempt 2: the import
   `Mathlib.Algebra.BigOperators.Group.Finset` no longer exists in this
   Mathlib (renamed to `...Finset.Basic`); the scaffold's `Solution.lean`
   uses `import Challenge` (`import Mathlib`) so it is unaffected, but the
   scratch check was fixed accordingly.

Written, not verified — CI is the checker via a future PR. Re-run
`lake build Challenge` (then `Solution`) on a quiet cell or let CI do it.

## Next steps (need Sven's tap for each)

1. Elaborate lemmas (A)–(E) and the main theorem; confirm Mathlib names
   flagged CHECK in Solution.lean.
2. Create a Palomar entry for erdos_675, then a fc PR replacing the sorry
   in `variants.squarefree` with the proof (+ `formal_proof` link).
3. Do NOT touch `parts.iii` / `variants.brun` in that PR.
