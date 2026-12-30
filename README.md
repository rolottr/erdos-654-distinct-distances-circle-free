# Pinned distances in general position with a centered circle cap

**v0.1.0 · Preliminary partial results for the Erdős–Pach variant of [Erdős #654](https://www.erdosproblems.com/654).** The Lean proofs cover boundedly many isosceles shapes and give necessary conditions for counterexamples. The full variant remains unresolved here.

## Question

For a finite set A in the Euclidean plane, let d(x) count distinct distances
from x to points of A other than x. Assume that no three points are collinear,
no four lie on a common circle, and each circle centered at a point of A
contains at most two other members of A.

For every ε > 0 and all sufficiently large n, does every such n-point set
contain an x with **d(x) > (1−ε)n**? In [Pin654.lean](Pin654.lean) the proposition is

```lean
def Target : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → InGeneralPosition A →
    AtMostTwoPerCircle A → ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)
```

[Alignment.lean](Alignment.lean) compares this proposition with the extracted
type of [`Erdos654.erdos_654.variants.erdos_pach`](https://github.com/google-deepmind/formal-conjectures/blob/b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1/FormalConjectures/ErdosProblems/654.lean).
The extraction specializes the affine space to the plane and makes the
triplewise predicate explicit. `Reference654.distance_eq` compares the distance
images by membership. `Reference654.target_eq` then proves equality of
propositions. No proof of the upstream question is imported or supplied.

## Results

An isosceles shape is the squared base length divided by the squared leg
length. Both orientations count as one shape. The bound m on the number of
shapes is fixed before n grows, but the list may depend on the point set.

* **Bounded shapes.** With no three collinear, the number of ordered isosceles
  triples from any list of at most m shapes is o(n²), uniformly over the list
  (`ordered_shape_sparsity`). If all isosceles triangles use that list, the
  sum of d(x) exceeds (1−ε)n² for all sufficiently large n
  (`mean_few_shapes`). Neither circle condition is needed for this mean bound.
  The corresponding special case of the question is `erdos_pach_few_shapes`.
* **Reconstruction.** Under the full hypotheses, if all pins fail the strict
  inequality, there is a subset S with ε|S|² ≤ 32(⌊log₂ n⌋+2)n.
  Each point outside S is the unique intersection of two perpendicular
  bisectors of disjoint pairs from S. The target is equivalent to its
  restriction to sets with such a seed (`target_iff_small_seed`).
* **Shapes outside a given list.** A double radius has exactly two other
  points at that distance. In any sufficiently large failure, for every
  list of at most m shapes, all but fewer than n/q pins have at least
  εn/2−1 double radii with shape outside the list, for any fixed positive
  integer q (`obstruction`). The exceptional pins may depend on the list.

[Pin654.lean](Pin654.lean) proves the deficit identity d(x) + t(x) + 1 = n
for t(x) double radii and develops reconstruction by coloring. [Angle.lean](Angle.lean)
uses additive counting and triangle removal to bound patterns from finitely
many maps. [Shapes.lean](Shapes.lean) converts each shape to at most two
rotations and proves the results above in `Pin654.Angle`. There is no uniform
estimate here for an unbounded number of shapes.

## Finite evidence

The [grid checks](checks/proof.md) cover 2,446 eligible subsets of a 4 × 4
grid, as well as separate tests of counting and shape identities. The
[configuration checks](compute/report.md) include a 64-point set satisfying
both general position and the centered cap, with 15 double radii and 48
distances per pin. The examples certify only the indicated finite cases.
They establish neither an asymptotic construction nor an optimal bound.

## How to verify

On Linux with Git, Bash, GNU coreutils, curl, Python 3.10+ and Elan installed,
run the following from the repository root with network access.

```sh
./verify.sh
```

The script verifies the file hashes, re-extracts the target from four
SHA-256-pinned files, and runs both Python packets in temporary directories.
It checks the output hashes, constants, six planted faults and two restored
controls. Each verifier invocation has a ten-second timeout and a 2 GiB
address-space limit. Run `python3 scripts/gate0.py` for just these finite checks.

The script then rebuilds all four local modules from scratch with Lean
4.34.1 and the locked Mathlib dependencies, using the Mathlib cache on a
fresh checkout. It replays each module in its own `leanchecker` process with
one Lean thread and checks `#print axioms` for all 23 public theorems.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The compiler,
kernel, pinned dependencies and Python runtime are trusted. CI runs the same command.

## Prior work and authorship

The two original questions allowing collinearities have answers from
Aletheia (Feng et al.) and Solved Conjectures. The distinct hypotheses and
related formalizations are documented in the [2026-12-30 source review](PRIOR_WORK.md).

Nicolas Fernando Martini <nmartini.dev@gmail.com> · [Apache-2.0](LICENSE) ·
[Citation](CITATION.cff). OpenAI models assisted with Lean proofs, checks and
packaging. Gemini assisted with the finite configurations, exact verifier and
independent cross-family review. No human peer review or priority claim is
implied. Adapted definitions retain
the Formal Conjectures Authors’ notices.
