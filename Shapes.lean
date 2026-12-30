import Angle

open Finset Filter Classical
noncomputable section

namespace Pin654.Angle

private def turn (a b : ℝ) : Point →+ Point where
  toFun p := !₂[a * p 0 - b * p 1, b * p 0 + a * p 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring

private theorem turn_injective {a b : ℝ} (h : a^2 + b^2 ≠ 0) :
    Function.Injective (turn a b) := by
  intro u v he
  have h₀ := congrArg (fun p : Point => p 0) he
  have h₁ := congrArg (fun p : Point => p 1) he
  simp [turn] at h₀ h₁
  ext i
  apply mul_left_cancel₀ h
  fin_cases i
  · change _ * u 0 = _ * v 0
    linear_combination a * h₀ + b * h₁
  · change _ * u 1 = _ * v 1
    linear_combination a * h₁ - b * h₀

private theorem turn_allowed {a b : ℝ} (h : a^2 + b^2 = 1) (ha : a < 1) :
    Admissible (turn a b) := by
  refine ⟨turn_injective (by linarith),?_⟩
  have e : (fun x => x - turn a b x) = ⇑(turn (1-a) (-b)) := by
    funext x
    ext i
    fin_cases i <;> simp [turn] <;> ring
  rw [e]
  apply turn_injective
  nlinarith

private def options (r : ℝ) : Finset (Point →+ Point) :=
  let a := 1 - r/2
  let b := Real.sqrt (1 - a^2)
  {turn a b, turn a (-b)}

private theorem coords (x y : Point) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem orientation {x y z : Point} {r : ℝ}
    (hy : y ≠ x) (hne : y ≠ z) (he : dist y x = dist z x)
    (hr : dist y z ^ 2 = r * dist y x ^ 2) :
    ∃ R ∈ options r, Admissible R ∧ x + R (y-x) = z := by
  let u := y - x
  let v := z - x
  let N := dist y x ^ 2
  let a := 1 - r/2
  let b := (u 0 * v 1 - u 1 * v 0) / N
  have hN : 0 < N := pow_pos (dist_pos.mpr hy) _
  have un : u 0 ^ 2 + u 1 ^ 2 = N := by simp [u,N,coords]
  have vn : v 0 ^ 2 + v 1 ^ 2 = N := by rw [show N = dist z x ^ 2 by simp [N,he]]; simp [v,coords]
  have hp : 0 < r * N := hr ▸ (pow_pos (dist_pos.mpr hne) 2)
  have ha : a < 1 := by
    have := pos_of_mul_pos_left hp hN.le
    dsimp [a]
    linarith
  have du : (u 0 - v 0)^2 + (u 1 - v 1)^2 = r * N := by
    change _ = r * dist y x ^ 2
    rw [← hr, coords]
    simp [u,v]
  have dot : a * N = u 0 * v 0 + u 1 * v 1 := by
    dsimp [a]
    linarith
  have det : b * N = u 0 * v 1 - u 1 * v 0 := div_mul_cancel₀ _ hN.ne'
  have hu : a^2 + b^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hN.ne')
    rw [add_mul,← mul_pow,← mul_pow,dot,det,one_mul]
    calc
      _ = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = N^2 := by rw [un,vn,sq]
  refine ⟨turn a b,?_,turn_allowed hu ha,?_⟩
  · have hh : Real.sqrt (1-a^2) = |b| := by
      rw [show 1-a^2 = b^2 by linarith,Real.sqrt_sq_eq_abs]
    change turn a b ∈ ({turn a (Real.sqrt (1-a^2)),turn a (-Real.sqrt (1-a^2))} :
      Finset (Point →+ Point))
    rw [hh]
    rcases le_total 0 b with h | h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h]
  · have hturn : turn a b u = v := by
      ext i
      fin_cases i <;> simp [turn] <;> apply mul_right_cancel₀ hN.ne'
      · linear_combination u 0 * dot - u 1 * det + v 0 * un
      · linear_combination u 0 * det + u 1 * dot + v 1 * un
    change x + turn a b u = z
    rw [hturn]
    exact add_sub_cancel _ _

private def menu (Q : Finset ℝ) :=
  (Q.biUnion options).filter Admissible

private theorem menu_size (Q : Finset ℝ) : #(menu Q) ≤ 2 * #Q := by
  calc
    _ ≤ _ := card_filter_le _ _
    _ ≤ ∑ r ∈ Q, #(options r) := card_biUnion_le
    _ ≤ ∑ _ ∈ Q, 2 := by
      refine sum_le_sum fun r _ => ?_
      unfold options
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [mul_comm]

/-- Ties represented by a squared base-to-leg ratio from Q. -/
def shapeTies (A : Finset Point) (Q : Finset ℝ) (x : Point) :=
  (ties A x).filter fun r => ∃ y ∈ fiber A x r, ∃ z ∈ fiber A x r, y ≠ z ∧
    ∃ q ∈ Q, dist y z ^ 2 = q * dist y x ^ 2

private theorem shape_subset (A : Finset Point) (Q : Finset ℝ) (x : Point) :
    shapeTies A Q x ⊆ covered A (menu Q) x := by
  intro r hr
  obtain ⟨ht,y,hy,z,hz,hne,q,hq,he⟩ := mem_filter.mp hr
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨R,hR,had,hturn⟩ := orientation (mem_erase.mp hy).1 hne (hy'.trans hz'.symm) he
  refine mem_filter.mpr ⟨ht,R,mem_filter.mpr ⟨mem_biUnion.mpr ⟨q,hq,hR⟩,had⟩,y,
    mem_filter.mpr ⟨mem_of_mem_erase hy,?_⟩,hy'⟩
  rw [hturn]
  exact mem_of_mem_erase hz

/-- Uniform subquadratic bound for the contribution from any fixed number of shapes.
Q may depend on the set. No restriction is placed on the shapes outside Q. -/
theorem shape_sparsity (m k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A →
    ∀ Q : Finset ℝ, #Q ≤ m → k * (∑ x ∈ A, #(shapeTies A Q x)) < n^2 := by
  filter_upwards [bounded_maps (2*m) k hk] with n hn A hA gp Q hQ
  have hc := hn A hA gp (menu Q) ((menu_size Q).trans (Nat.mul_le_mul_left _ hQ))
    (fun _ hr => (mem_filter.mp hr).2)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum
    fun x _ => card_le_card (shape_subset A Q x))) hc

def FewShapes (A : Finset Point) (m : ℕ) : Prop :=
  ∃ Q : Finset ℝ, #Q ≤ m ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    y ≠ z → dist y x = dist z x → ∃ q ∈ Q, dist y z ^ 2 = q * dist y x ^ 2

/-- The Erdős–Pach conclusion when all isosceles triangles together realize
at most m similarity classes. Both orientations of each shape are allowed. -/
theorem erdos_pach_few_shapes (m : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n →
      InGeneralPosition A → AtMostTwoPerCircle A → FewShapes A m →
      ∃ x ∈ A, (1-ε) * n < (distinctDistancesFrom A x : ℝ) := by
  intro ε hε
  filter_upwards [bounded_variant (2*m) ε hε] with n hn A hA gp cap hf
  obtain ⟨Q,hQ,hf⟩ := hf
  refine hn A hA gp cap ⟨menu Q,(menu_size Q).trans (Nat.mul_le_mul_left _ hQ),
    fun _ hr => (mem_filter.mp hr).2,?_⟩
  intro x hx r hr
  have hs : r ∈ shapeTies A Q x := by
    obtain ⟨y,z,hne,he⟩ := card_eq_two.mp (mem_filter.mp hr).2
    have hy : y ∈ fiber A x r := by simp [he]
    have hz : z ∈ fiber A x r := by simp [he]
    refine mem_filter.mpr ⟨hr,y,hy,z,hz,hne,hf x hx y (mem_of_mem_erase (mem_filter.mp hy).1)
      z (mem_of_mem_erase (mem_filter.mp hz).1) hne ?_⟩
    exact (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  exact (mem_filter.mp (shape_subset A Q x hs)).2

/-- A seed of size O(√(n log n / ε)), with the logarithm rounded down. -/
def SmallSeed (ε : ℝ) (A : Finset Point) : Prop :=
  ∃ S, Generated A S ∧ ε * (#S : ℝ)^2 ≤ 32 * (↑(Nat.log 2 #A) + 2) * #A

private theorem scale {t : ℝ} (ht : 2 < t) :
    ∃ k : ℕ, 0 < k ∧ 2 * (k : ℝ)^2 < t ∧ t ≤ 8 * (k : ℝ)^2 := by
  have he : ∃ j : ℕ, t ≤ 2 * ((j : ℝ)+1)^2 := by
    obtain ⟨j,hj⟩ := exists_nat_gt t
    refine ⟨j,?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let k := Nat.find he
  have h : t ≤ 2 * ((k : ℝ)+1)^2 := Nat.find_spec he
  have hp : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    norm_num at h
    linarith
  refine ⟨k,hp,?_,?_⟩
  · have hh : ¬ t ≤ 2 * (((k-1 : ℕ) : ℝ)+1)^2 :=
      Nat.find_min he (show k-1 < k by omega)
    rw [Nat.cast_sub hp, Nat.cast_one,sub_add_cancel] at hh
    exact lt_of_not_ge hh
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast hp
    calc
      _ ≤ _ := h
      _ ≤ 2 * (2 * (k : ℝ))^2 := by gcongr; linarith
      _ = _ := by ring

private theorem deficit_lower {A : Finset Point} {ε : ℝ} {x : Point}
    (cap : AtMostTwoPerCircle A) (hx : x ∈ A)
    (hf : (distinctDistancesFrom A x : ℝ) ≤ (1-ε) * #A) :
    ε * #A ≤ (#(ties A x) : ℝ) + 1 := by
  have hd : (distinctDistancesFrom A x : ℝ) + #(ties A x) + 1 = #A :=
    by exact_mod_cast deficit cap hx
  linarith

theorem small_seed_of_failure {A : Finset Point} {ε : ℝ} (hε : 0 < ε)
    (gp : InGeneralPosition A) (cap : AtMostTwoPerCircle A)
    (hf : ∀ x ∈ A, (distinctDistancesFrom A x : ℝ) ≤ (1-ε) * #A) :
    SmallSeed ε A := by
  let j := Nat.log 2 #A + 1
  have hj : #A ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) #A).le
  have hp : (0 : ℝ) < ↑(j+1 : ℕ) := by positivity
  have he : (↑(Nat.log 2 #A) + 2 : ℝ) = ↑(j+1 : ℕ) := by simp [j]; ring
  unfold SmallSeed
  rw [he]
  by_cases ht : 2 < ε * #A / (↑(j+1 : ℕ) : ℝ)
  · obtain ⟨k,hk,hlo,hhi⟩ := scale ht
    have hm : ∀ x ∈ A, 2 * k^2 * (j+1) ≤ #(ties A x) := by
      intro x hx
      have hh := ((lt_div_iff₀ hp).mp hlo).trans_le (deficit_lower cap hx (hf x hx))
      have hh' : 2 * k^2 * (j+1) < #(ties A x) + 1 := by exact_mod_cast hh
      omega
    have hpos : (0 : ℝ) < #A := pos_of_mul_pos_right
      (lt_trans (by positivity) ((lt_div_iff₀ hp).mp ht)) hε.le
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by exact_mod_cast hpos)
    have hkj : k ≤ 2^j := by
      have hk₂ : k ≤ 2 * k^2 * (j+1) := by
        have h₁ : k ≤ 2*k^2 := by nlinarith
        exact h₁.trans (Nat.le_mul_of_pos_right _ (by omega))
      exact hk₂.trans ((hm x hx).trans ((show #(ties A x) ≤ #A by
        have := deficit cap hx
        omega).trans hj))
    let _ : NeZero k := ⟨hk.ne'⟩
    obtain ⟨S,hS,hs⟩ := layered_reconstruction gp hkj hm
    refine ⟨S,hS,?_⟩
    have hs' : (k : ℝ) * #S ≤ 2 * (#A : ℝ) := by exact_mod_cast hs
    have hu := (div_le_iff₀ hp).mp hhi
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = ε * #A * (#S : ℝ)^2 := by ring
      _ ≤ 8 * (k : ℝ)^2 * ↑(j+1 : ℕ) * (#S : ℝ)^2 := by gcongr
      _ = 8 * ↑(j+1 : ℕ) * ((k : ℝ) * #S)^2 := by ring
      _ ≤ 8 * ↑(j+1 : ℕ) * (2 * (#A : ℝ))^2 := by gcongr
      _ = _ := by ring
  · refine ⟨A,⟨Subset.rfl,fun _ hx h => (h hx).elim⟩,?_⟩
    have hh := (div_le_iff₀ hp).mp (le_of_not_gt ht)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem target_iff_small_seed :
    Target ↔ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point,
      #A = n → InGeneralPosition A → AtMostTwoPerCircle A → SmallSeed ε A →
      ∃ x ∈ A, (1-ε) * n < (distinctDistancesFrom A x : ℝ) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn A hA gp cap _
    exact hn A hA gp cap
  intro h ε hε
  filter_upwards [h ε hε] with n hn A hA gp cap
  subst n
  by_contra! hfail
  obtain ⟨x,hx,he⟩ := hn A rfl gp cap (small_seed_of_failure hε gp cap hfail)
  exact (hfail x hx).not_gt he

/-- At these pins the untallied shapes contribute less than half the deficit
threshold, including the unit lost on removing the pin itself. -/
def exceptional (A : Finset Point) (Q : Finset ℝ) (ε : ℝ) :=
  A.filter fun x => 2 * ((#(ties A x \ shapeTies A Q x) : ℝ) + 1) < ε * #A

/-- Necessary conditions for a failure, simultaneous for every choice of m shapes.
The exception fraction 1/q can be made arbitrarily small. -/
theorem obstruction (ε : ℝ) (hε : 0 < ε) (m q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → InGeneralPosition A → AtMostTwoPerCircle A →
      (∀ x ∈ A, (distinctDistancesFrom A x : ℝ) ≤ (1-ε) * n) →
      SmallSeed ε A ∧ ∀ Q : Finset ℝ, #Q ≤ m → q * #(exceptional A Q ε) < n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε)
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * q / ε)
  have hk' : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_of_le_of_lt (by positivity) hk)
  filter_upwards [shape_sparsity m k hk', eventually_ge_atTop N] with n hn hn' A hA gp cap hf
  subst n
  have ht : 2 < ε * #A := (div_lt_iff₀' hε).mp (hN.trans_le (Nat.cast_le.mpr hn'))
  refine ⟨small_seed_of_failure hε gp cap hf,?_⟩
  intro Q hQ
  let E := exceptional A Q ε
  have hpos : (0 : ℝ) < #A := pos_of_mul_pos_right (by linarith : 0 < ε * #A) hε.le
  have he (x : Point) (hx : x ∈ E) : (q : ℝ) * #A ≤ (k : ℝ) * #(shapeTies A Q x) := by
    obtain ⟨hx,hsmall⟩ := mem_filter.mp hx
    have low := deficit_lower cap hx (hf x hx)
    have sub : shapeTies A Q x ⊆ ties A x := filter_subset _ _
    have hsplit : (#(ties A x \ shapeTies A Q x) : ℝ) + #(shapeTies A Q x) = #(ties A x) :=
      by exact_mod_cast card_sdiff_add_card_eq_card sub
    have hbig : ε * #A ≤ 2 * (#(shapeTies A Q x) : ℝ) := by linarith
    have hratio := (div_lt_iff₀ hε).mp hk
    linarith [mul_lt_mul_of_pos_right hratio hpos,
      mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg (α := ℝ) k)]
  have he' (x : Point) (hx : x ∈ E) : q * #A ≤ k * #(shapeTies A Q x) := by
    exact_mod_cast he x hx
  apply Nat.lt_of_mul_lt_mul_right (a := #A)
  calc
    _ = ∑ _x ∈ E, q * #A := by simp; ring
    _ ≤ ∑ x ∈ E, k * #(shapeTies A Q x) := sum_le_sum he'
    _ ≤ ∑ x ∈ A, k * #(shapeTies A Q x) := sum_le_sum_of_subset (filter_subset _ _)
    _ < _ := by rw [← mul_sum,← pow_two]; exact hn A rfl gp.1 Q hQ

/-- Ordered leaves of isosceles triangles at x with a prescribed set of shapes.
This counts all multiplicities, even when a circle contains more than two leaves. -/
def isoPairs (A : Finset Point) (Q : Finset ℝ) (x : Point) :=
  A.offDiag.filter fun p => dist p.1 x = dist p.2 x ∧
    ∃ r ∈ Q, dist p.1 p.2 ^ 2 = r * dist p.1 x ^ 2

private theorem isoPairs_bound (A : Finset Point) (Q : Finset ℝ) (x : Point) :
    #(isoPairs A Q x) ≤ ∑ R ∈ menu Q, #(partners A R x) := by
  let G := fun R : Point →+ Point => (partners A R x).image fun y => (y,x + R (y-x))
  have hs : isoPairs A Q x ⊆ (menu Q).biUnion G := by
    rintro ⟨y,z⟩ h
    obtain ⟨hp,he,r,hr,hd⟩ := mem_filter.mp h
    obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hp
    change dist y x = dist z x at he
    have hyx : y ≠ x := by
      intro heq
      subst y
      simp only [dist_self, eq_comm (a := (0 : ℝ)),dist_eq_zero] at he
      exact hne he.symm
    obtain ⟨R,hR,had,ht⟩ := orientation hyx hne he hd
    exact mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_biUnion.mpr ⟨r,hr,hR⟩,had⟩,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ht.symm ▸ hz⟩,Prod.ext rfl ht⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem ordered_shape_sparsity (m k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A →
    ∀ Q : Finset ℝ, #Q ≤ m → k * (∑ x ∈ A, #(isoPairs A Q x)) < n^2 := by
  filter_upwards [bounded_patterns (2*m) k hk] with n hn A hA gp Q hQ
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => isoPairs_bound A Q x))
    (hn A hA gp (menu Q) ((menu_size Q).trans (Nat.mul_le_mul_left _ hQ))
      (fun _ hr => (mem_filter.mp hr).2))

private theorem distance_budget {A : Finset Point} {Q : Finset ℝ} {x : Point} (hx : x ∈ A)
    (hc : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → dist y x = dist z x →
      ∃ q ∈ Q, dist y z ^ 2 = q * dist y x ^ 2) :
    #A ≤ distinctDistancesFrom A x + #(isoPairs A Q x) + 1 := by
  let E := (isoPairs A Q x).image Prod.fst
  let B := A.erase x \ E
  let f := fun y : Point => dist y x
  have hi : Set.InjOn f (B : Set Point) := by
    intro y hy z hz he
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have hy' := mem_of_mem_erase hy
    have hz' := mem_of_mem_erase (mem_sdiff.mp hz).1
    by_contra hne
    have hp : (y,z) ∈ isoPairs A Q x :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy',hz',hne⟩,he,hc y hy' z hz' hne he⟩
    exact hn (mem_image.mpr ⟨(y,z),hp,rfl⟩)
  have hB : #B ≤ distinctDistancesFrom A x := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_mono f sdiff_subset)
  have hsub : A.erase x ⊆ B ∪ E := by
    intro y hy
    by_cases h : y ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
  rw [← card_erase_add_one hx]
  exact Nat.add_le_add_right ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add hB card_image_le))) 1

/-- Average version, using only the no-three-collinear hypothesis and a fixed
bound on the number of shapes. -/
theorem mean_few_shapes (m : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n →
      NonTrilinear A → FewShapes A m →
      (1-ε) * (n : ℝ)^2 < ∑ x ∈ A, (distinctDistancesFrom A x : ℝ) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ε)
  have hk' : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  filter_upwards [ordered_shape_sparsity m k hk', eventually_ge_atTop k]
    with n hn hn' A hA gp hf
  obtain ⟨Q,hQ,hc⟩ := hf
  let D := ∑ x ∈ A, distinctDistancesFrom A x
  let T := ∑ x ∈ A, #(isoPairs A Q x)
  have hs : n^2 ≤ D + T + n := by
    have hh := sum_le_sum (s := A) (fun x hx => distance_budget hx (hc x hx))
    simpa [sum_add_distrib, hA, D, T, pow_two] using hh
  have ht : k * T < n^2 := hn A hA gp Q hQ
  have hu : k * n^2 < k * D + 2 * n^2 := by
    have hv := Nat.mul_le_mul_left k hs
    have hw := Nat.mul_le_mul_right n hn'
    rw [mul_add,mul_add] at hv
    rw [← pow_two] at hw
    omega
  have hv : (k : ℝ) * (n : ℝ)^2 < k * (D : ℝ) + 2 * (n : ℝ)^2 := by exact_mod_cast hu
  have hr := (div_lt_iff₀ hε).mp hk
  rw [← Nat.cast_sum]
  change _ < (D : ℝ)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) k)
  linarith [mul_le_mul_of_nonneg_right hr.le (sq_nonneg (n : ℝ))]

end Pin654.Angle
