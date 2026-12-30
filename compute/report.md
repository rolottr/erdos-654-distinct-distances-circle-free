# Exact configurations

In an Eisenstein configuration the pair (u,v) represents u + vζ, with ζ = exp(iπ/3).
The squared norm is u² + uv + v². The verifier counts collinear triples via signed
areas. For each noncollinear triple it tests the lifted determinant against every
later point to detect a common circle. A collinear triple cannot lie on a circle.

For each pin x let t(x) count unordered pairs of distinct other points equidistant
from x. Write T for the sum over pins, and Lᵢ for the number of bases with exactly
i possible pins. In general position every bisector has at most two pins, so
T = L₁ + 2L₂. With the additional centered cap each tie uses a different radius,
and d(x) + t(x) + 1 = n. An equilateral triangle contributes three to T.

## Finite examples satisfying both conditions

| Set | n | T | Least t | Equilateral triangles |
| --- | ---: | ---: | ---: | ---: |
| B₈ | <!-- const:b8_n -->8<!-- /const --> | <!-- const:b8_T -->24<!-- /const --> | <!-- const:b8_min_t -->3<!-- /const --> | <!-- const:b8_eq -->8<!-- /const --> |
| B₈ × B₃ | <!-- const:b8x3_n -->24<!-- /const --> | <!-- const:b8x3_T -->168<!-- /const --> | <!-- const:b8x3_min_t -->7<!-- /const --> | <!-- const:b8x3_eq -->56<!-- /const --> |
| B₂₄ | <!-- const:b24_n -->24<!-- /const --> | <!-- const:b24_T -->171<!-- /const --> | <!-- const:b24_min_t -->6<!-- /const --> | <!-- const:b24_eq -->57<!-- /const --> |
| B₈² | <!-- const:b8_sq_n -->64<!-- /const --> | <!-- const:b8_sq_T -->960<!-- /const --> | <!-- const:b8_sq_min_t -->15<!-- /const --> | <!-- const:b8_sq_eq -->320<!-- /const --> |
| A₃ | <!-- const:a3_n -->27<!-- /const --> | <!-- const:a3_T -->192<!-- /const --> | <!-- const:a3_min_t -->7<!-- /const --> | <!-- const:a3_eq -->63<!-- /const --> |

The coordinates and coefficients are in [the verifier](verify_654_compute.py).
B₈² consists of sums a + (103 + 317ζ)b for a,b in B₈. The mixed product
uses b in {0,1,ζ}. A₃ is a sum of three scaled copies of that triangle.
B₈² has L₁ = <!-- const:b8_sq_L1 -->960<!-- /const --> and L₂ = <!-- const:b8_sq_L2 -->0<!-- /const -->. Every pin sees 48 distances
because the average and least tie counts both equal 15. Greedy one-step
seeds have sizes <!-- const:b8_onestep_S -->5<!-- /const -->, <!-- const:a3_onestep_S -->12<!-- /const --> and <!-- const:b8_sq_onestep_S -->24<!-- /const -->
for B₈, A₃ and B₈² respectively. Each omitted pin has two complete
double fibers within the chosen seed. Smaller seeds may exist.

A separate calculation on formal linear forms ±a, ±b, ±((1−ζ)a+ζb),
±(ζa−(1−ζ)b) verifies <!-- const:b8_sym_identities -->8<!-- /const --> equilateral identities. These
identities alone do not ensure distinct points or general position. No
claim about arbitrary powers of a configuration follows from this table.

## Controls and algebraic test

* The [Feng et al.](https://arxiv.org/abs/2601.22401) two-axis construction
  at m = 10 has <!-- const:fe26_n -->40<!-- /const --> points, <!-- const:fe26_conc4 -->0<!-- /const --> concyclic quadruples and
  <!-- const:fe26_col3 -->2280<!-- /const --> collinear triples. Its largest centered multiplicity is
  <!-- const:fe26_maxC -->2<!-- /const --> and its largest distance count is <!-- const:fe26_max_d -->29<!-- /const -->.
* The rhombus products R₂ and R₃ have <!-- const:r2_n -->16<!-- /const --> and <!-- const:r3_n -->64<!-- /const --> points and
  T = <!-- const:r2_T -->104<!-- /const --> and <!-- const:r3_T -->1088<!-- /const -->. Their largest centered multiplicities are
  <!-- const:r2_maxC -->3<!-- /const --> and <!-- const:r3_maxC -->3<!-- /const -->, so the cap fails.
* For each of the 128 orientations of the seven Fano lines, the system
  p + ωq + ω²r = 0 on each oriented triple, where ω = ζ², has nullity
  <!-- const:sts7_max_nullity -->1<!-- /const --> by elimination over ℚ(ζ). Rank is unchanged over ℂ.
  Constants span the kernel, ruling out a nonconstant realization with
  every line equilateral.

## Additional counts

For B₈, L₁ = <!-- const:b8_L1 -->24<!-- /const --> and L₂ = <!-- const:b8_L2 -->0<!-- /const -->. R₂ contains <!-- const:r2_eq -->28<!-- /const --> equilateral
triangles. For B₈² the fraction T/n² rounds to <!-- const:b8_sq_T_over_n2 -->0.2344<!-- /const --> and the
seed occupies <!-- const:b8_sq_onestep_frac -->0.375<!-- /const --> of the set.

Let M count ordered pairs (a,b), including a = b, for which a + ζ(b−a)
belongs to the set. B₈, B₂₄ and B₈² give <!-- const:b8_M_plus -->32<!-- /const -->, <!-- const:b24_M_plus -->195<!-- /const --> and
<!-- const:b8_sq_M_plus -->1024<!-- /const --> respectively. For comparison, the values of log(M)/log(n)
for the base triangle, rhombus, B₈ and B₂₄ are approximately <!-- const:a_exp -->1.63093<!-- /const -->,
<!-- const:r_exp -->1.66096<!-- /const -->, <!-- const:b8_exp -->1.66667<!-- /const --> and <!-- const:b24_exp -->1.65919<!-- /const -->. These decimals describe finite inputs.
