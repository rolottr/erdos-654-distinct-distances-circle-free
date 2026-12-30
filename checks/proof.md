# Finite checks for the reconstruction reduction

Exhaust all nonempty subsets of size at most six of the integer square {0,1,2,3}². Reject collinear triples and zero lifted determinants, then check the line cap and uniqueness. On sets with the centered cap, compare direct triangle counts with fiber counts and test all two-pair intersections by Cramer's rule. There are <!-- const:eligible -->2446<!-- /const --> eligible sets in <!-- const:types -->22<!-- /const --> classes indexed by size, L1, L2, and least tie count. Of these sets <!-- const:kites -->474<!-- /const --> have a kite.

The separate matching test enumerates every coloring of one through five disjoint pairs by one through three colors. It overwrites any pair with color zero when at most one pair is already zero. It checks the maximum number of preimages and the bad-color count against the exact binomial formula. Additional probes use that formula up to ten thousand pairs. These are finite checks only. The signed-axis controls violate general position.

Run verify.py without arguments. Use --self-test for a tightened line cap (exit 10), --self-test --control for the restored cap (exit 0), and --emit to regenerate constants.

For the fixed-angle reduction, check all <!-- const:apfree -->277<!-- /const --> nonempty three-term-progression-free subsets of {0,…,9} with at most six elements. Verify the tripartite construction and dense-subset selection on the inputs in check_angles. Additional interval examples exercise the selection at density at least one half. No finite grid test certifies the triangle removal lemma.

For the shape specialization, check all <!-- const:ratios -->744<!-- /const --> ordered pairs of distinct nonzero equal-length integer vectors in {−5,…,5}². Compute normalized dot and determinant exactly, check the rotation and both injectivity conditions, then group by squared base-to-leg ratio and check at most two orientations per ratio.

For the quantitative obstruction, test endpoint deficits t with 2k³ ≤ t < 2(k+1)³ at k from 1 to 10000 as listed in check_thresholds. Test the cubic size inequality and the integer threshold for the number of exceptional pins. These probes test algebraic transfer independently of a geometric realization.

The layered refinement counts colorings with at most d complete pairs by the exact binomial formula. Test adjacent layers up through d=j at m=2k²(j+1) for the k and j lists in layers. The size transfer uses bit lengths, integer square roots and n up to a billion.

For the version without either circle restriction, enumerate the ordered equal-distance pairs at each pin for every nonempty subset of the 3×3 square, including degeneracies. Check the deficit bound and injectivity into the records of the first leaf, shape ratio and orientation.

Two construction probes use exact integer coordinates. The two axes with signed powers of 2 and 3 of exponents 10 through m+9 are bent by replacing the transverse coordinate with x² or x²+x³ after multiplying the longitudinal coordinate by 10³⁰. For m=2,4,6,8 the first version has a cyclic quadruple. The second version passes both hypotheses but has no ties. For q=(−8+4i)/5 the points 1,q,q² make a tie at 1, but 1,q²,q³ are collinear. Keep exponents congruent to 0,1,2 modulo 4 or 5 in two, four or eight blocks. Step 4 leaves another collinearity. Step 5 retains just one tie per block and the minimum is zero. All these outcomes concern only the specified finite instances.
