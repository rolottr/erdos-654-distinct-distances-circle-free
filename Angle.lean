import Pin654

/-!
Uniform sparsity for one prescribed rotation. Dense restricted sums give a large
subset with small difference set. On an AP-free set the latter is impossible by
triangle removal, applied to the triples (t-x,t,t+x).
-/

open Finset Filter Classical SimpleGraph TripartiteFromTriangles
open scoped Pointwise
noncomputable section

namespace Pin654.Angle

variable {H : Finset Point}

private def triple (H : Finset Point) (p : ↥H × ↥H) :
    ↥(H - H) × ↥H × ↥(H + H) :=
  (⟨p.1.val - p.2.val, mem_sub.mpr ⟨_,p.1.property,_,p.2.property,rfl⟩⟩,
   p.1, ⟨p.1.val + p.2.val, mem_add.mpr ⟨_,p.1.property,_,p.2.property,rfl⟩⟩)

private def triangles (H : Finset Point) := univ.image (triple H)

private theorem num_triangles (H : Finset Point) : #(triangles H) = #H ^ 2 := by
  have hi : Function.Injective (triple H) := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    have htu : t = u := congrArg (fun p => p.2.1) he
    subst u
    have hxy : t.val + x.val = t.val + y.val := congrArg (fun p => p.2.2.val) he
    rw [Subtype.ext (add_left_cancel hxy)]
  simp [triangles, card_image_of_injective _ hi, pow_two]

private theorem decode {a : ↥(H - H)} {b : ↥H} {c : ↥(H + H)}
    (h : (a,b,c) ∈ triangles H) :
    ∃ x ∈ H, a.val = b.val - x ∧ c.val = b.val + x := by
  obtain ⟨⟨t,x⟩,_,he⟩ := mem_image.mp h
  change (⟨_,_⟩,t,⟨_,_⟩) = (a,b,c) at he
  cases he
  exact ⟨x.val,x.property,rfl,rfl⟩

private theorem middle {a : ↥(H - H)} {b : ↥H} {c : ↥(H + H)}
    (h : (a,b,c) ∈ triangles H) :
    a.val + c.val = b.val + b.val := by
  obtain ⟨x,_,ha,hc⟩ := decode h
  rw [ha,hc]
  abel

private instance (H : Finset Point) : ExplicitDisjoint (triangles H) where
  inj₀ a b c a' h h' := Subtype.ext (add_right_cancel ((middle h).trans (middle h').symm))
  inj₁ a b c b' h h' := by
    have hh := (middle h).symm.trans (middle h')
    apply Subtype.ext
    calc
      _ = (1/2 : ℝ) • (b.val + b.val) := by module
      _ = (1/2 : ℝ) • (b'.val + b'.val) := by rw [hh]
      _ = _ := by module
  inj₂ a b c c' h h' := Subtype.ext (add_left_cancel ((middle h).trans (middle h').symm))

private theorem no_extra (hH : ThreeAPFree (H : Set Point)) :
    NoAccidental (triangles H) where
  eq_or_eq_or_eq a a' b b' c c' ha hb hc := by
    obtain ⟨x,hx,ha',hc₁⟩ := decode ha
    obtain ⟨y,hy,ha₁,hc₂⟩ := decode hb
    obtain ⟨z,hz,ha₂,_⟩ := decode hc
    have hxy : x = y := hH hx hy hz (by
      linear_combination (norm := abel) hc₂ - hc₁ + ha₂ - ha₁)
    left
    apply Subtype.ext
    rw [ha₁,ha',hxy]
    exact congrArg (fun v => v - y) (add_right_cancel (hc₂.symm.trans (hc₁.trans (by rw [hxy]))))

private def density (D : ℕ) : ℝ := ((D + 1 + (D : ℝ)^2)^2)⁻¹

private theorem count_cliques {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T : Finset (α × β × γ)) [ExplicitDisjoint T] [NoAccidental T] {ε : ℝ}
    (h : ε * ((Fintype.card α + Fintype.card β + Fintype.card γ)^2 : ℕ) ≤ #T) :
    triangleRemovalBound ε * ((Fintype.card α : ℝ) + Fintype.card β + Fintype.card γ)^3 ≤ #T := by
  have hh := (farFromTriangleFree T h).le_card_cliqueFinset
  rw [card_triangles] at hh
  simpa only [Fintype.card_sum,Nat.cast_add,add_assoc] using hh

private theorem ap_bound (hH : ThreeAPFree (H : Set Point)) (hne : 0 < #H)
    {D : ℕ} (hD : #(H - H) ≤ D * #H) :
    triangleRemovalBound (density D) * (#H : ℝ) ≤ 1 := by
  have hs : #(H + H) ≤ D^2 * #H := by
    apply Nat.le_of_mul_le_mul_right _ hne
    calc
      _ ≤ _ := ruzsa_triangle_inequality_add_sub_sub H H H
      _ ≤ _ := Nat.mul_le_mul hD hD
      _ = _ := by ring
  let _ : NoAccidental (triangles H) := no_extra hH
  have hf : density D * ((Fintype.card ↥(H-H) + Fintype.card ↥H + Fintype.card ↥(H+H))^2 : ℕ) ≤ #(triangles H) := by
    rw [num_triangles]
    simp only [Fintype.card_coe, Nat.cast_pow, Nat.cast_add, density]
    rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    gcongr
    have h₁ : (#(H-H) : ℝ) ≤ D * (#H : ℝ) := by exact_mod_cast hD
    have h₂ : (#(H+H) : ℝ) ≤ (D : ℝ)^2 * #H := by exact_mod_cast hs
    linarith
  have hr := count_cliques (triangles H) hf
  rw [num_triangles] at hr
  simp only [Fintype.card_coe,Nat.cast_pow] at hr
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (#H : ℝ)^2 by positivity)
  rw [one_mul,mul_assoc,← pow_succ']
  apply le_trans _ hr
  have ht := triangleRemovalBound_pos (show 0 < density D by unfold density; positivity)
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) #(H-H), Nat.cast_nonneg (α := ℝ) #(H+H)]

private def reps (Z : Finset Point) (d : Point) :=
  (Z ×ˢ Z).filter fun p => p.1 - p.2 = d

private theorem rep_bound (D Z : Finset Point) :
    (∑ d ∈ D, #(reps Z d)) ≤ #Z^2 := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p : Point × Point => p.1 - p.2)]
  simpa [pow_two] using (card_filter_le (Z ×ˢ Z) (fun p => p.1 - p.2 ∈ D))

private def popular (K : ℕ) (Z : Finset Point) :=
  (Z - Z).filter fun d => #Z ≤ K * #(reps Z d)

private theorem pop_size (K : ℕ) {Z : Finset Point} (hn : 0 < #Z) :
    #(popular K Z) ≤ K * #Z := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = ∑ _ ∈ popular K Z, #Z := by simp
    _ ≤ ∑ d ∈ popular K Z, K * #(reps Z d) := sum_le_sum fun d hd => (mem_filter.mp hd).2
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc,← pow_two]
      exact Nat.mul_le_mul_left _ (rep_bound _ _)

def neighbors (X Z : Finset Point) (y : Point) := X.filter fun x => x + y ∈ Z

private def misses (P B : Finset Point) (x : Point) :=
  B.filter fun t => x - t ∉ P

private def cost (P B : Finset Point) := ∑ x ∈ B, #(misses P B x)

private theorem sum_filters {α β : Type} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [∀ x y,Decidable (R x y)] :
    (∑ x ∈ s, #(t.filter (R x))) = #((s ×ˢ t).filter fun p => R p.1 p.2) := by
  have hh {ι : Type} (u : Finset ι) (p : ι → Prop) [DecidablePred p] :
      #(u.filter p) = ∑ i ∈ u, if p i then 1 else 0 := by simp
  simp_rw [hh, sum_product]

private theorem incidence_cost (X Y Z : Finset Point) (K : ℕ) :
    K * (∑ y ∈ Y, cost (popular K Z) (neighbors X Z y)) ≤ (#X)^2 * #Z := by
  let P := popular K Z
  let E := fun (y : Point) (p : Point × Point) =>
    p.1 + y ∈ Z ∧ p.2 + y ∈ Z ∧ p.1 - p.2 ∉ P
  have he (y : Point) : cost P (neighbors X Z y) = #((X ×ˢ X).filter (E y)) := by
    unfold cost misses
    rw [sum_filters _ _ (fun x t => x - t ∉ P)]
    congr 1
    ext p
    simp [E,neighbors]
    tauto
  have swap : (∑ y ∈ Y, #((X ×ˢ X).filter (E y))) =
      ∑ p ∈ X ×ˢ X, #(Y.filter fun y => E y p) := by
    rw [sum_filters, sum_filters _ _ (fun p y => E y p)]
    exact card_equiv (Equiv.prodComm _ _) (by simp [and_comm])
  change K * (∑ y ∈ Y, cost P (neighbors X Z y)) ≤ _
  simp_rw [he]
  rw [swap,mul_sum]
  calc
    _ ≤ ∑ _p ∈ X ×ˢ X, #Z := by
      refine sum_le_sum fun p _ => ?_
      let U := Y.filter fun y => E y p
      rcases U.eq_empty_or_nonempty with h | ⟨y,hy⟩
      · change K * #U ≤ _
        simp [h]
      obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hy).2
      have hd : p.1 - p.2 ∈ Z - Z := mem_sub.mpr ⟨_,h₁,_,h₂,by abel⟩
      have hup : K * #(reps Z (p.1-p.2)) < #Z :=
        lt_of_not_ge (fun hh => h₃ (mem_filter.mpr ⟨hd,hh⟩))
      apply le_trans _ hup.le
      apply Nat.mul_le_mul_left
      refine card_le_card_of_injOn (fun z => (p.1+z,p.2+z)) ?_ ?_
      · intro z hz
        obtain ⟨ha,hb,_⟩ := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by simp⟩
      · intro z _ w _ hw
        exact add_left_cancel (congrArg Prod.fst hw : p.1 + z = p.1 + w)
    _ = _ := by simp [pow_two]

def edges (X Y Z : Finset Point) := ∑ y ∈ Y, #(neighbors X Z y)

private theorem choose_row {X Y Z : Finset Point} {k n : ℕ} (hn : 0 < n)
    (hx : #X = n) (hy : #Y = n) (hz : #Z = n) (he : n^2 ≤ k * edges X Y Z) :
    ∃ B ⊆ X, n^2 + 16*k^2 * cost (popular (16*k^2) Z) B ≤ 2*k^2 * #B^2 := by
  let R := neighbors X Z
  let K := 16*k^2
  let P := popular K Z
  have hc : (edges X Y Z)^2 ≤ n * ∑ y ∈ Y, #(R y)^2 := by
    simpa [hy,R,edges] using sum_mul_sq_le_sq_mul_sq Y (fun _ => 1) (fun y => #(R y))
  have hs : n * n^2 ≤ k^2 * ∑ y ∈ Y, #(R y)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = (n^2)^2 := by ring
      _ ≤ (k * edges X Y Z)^2 := Nat.pow_le_pow_left he _
      _ ≤ _ := by
        rw [mul_pow, mul_left_comm n]
        exact Nat.mul_le_mul_left _ hc
  have hb : K * (∑ y ∈ Y, cost P (R y)) ≤ n * n^2 := by
    simpa [hx,hz,mul_comm] using incidence_cost X Y Z K
  have hsum : (∑ y ∈ Y, (n^2 + K * cost P (R y))) ≤ ∑ y ∈ Y, 2*k^2 * #(R y)^2 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hy, ← mul_sum, ← mul_sum, mul_assoc 2 (k^2)]
    omega
  obtain ⟨y,_,h⟩ := exists_le_of_sum_le (card_pos.mp (hy ▸ hn : 0 < #Y)) hsum
  exact ⟨R y,filter_subset _ _,h⟩

private def core (P B : Finset Point) := B.filter fun x => 4 * #(misses P B x) ≤ #B

private theorem core_size {B P : Finset Point} (hn : 0 < #B) (hc : 8 * cost P B ≤ #B^2) :
    #B ≤ 2 * #(core P B) := by
  let U := B.filter fun x => ¬ 4 * #(misses P B x) ≤ #B
  have hh : #U * #B ≤ 4 * cost P B := by
    calc
      _ = ∑ _x ∈ U, #B := by simp
      _ ≤ ∑ x ∈ U, 4 * #(misses P B x) :=
        sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  have hd : 2 * #U ≤ #B := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [pow_two] at hc
    rw [mul_assoc]
    omega
  have hf : #(core P B) + #U = #B := card_filter_add_card_filter_not _
  omega

private theorem core_differences (P B : Finset Point) :
    #(core P B - core P B) * #B ≤ 2 * #P^2 := by
  let D := core P B - core P B
  have many (d : Point) (hd : d ∈ D) : #B ≤ 2 * #(reps P d) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    let U := misses P B x ∪ misses P B y
    have hu : 2 * #U ≤ #B := by
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      have h₃ : #U ≤ _ := card_union_le (misses P B x) (misses P B y)
      omega
    have hr : #(B \ U) ≤ #(reps P (x-y)) := by
      refine card_le_card_of_injOn (fun t => (x-t,y-t)) ?_ ?_
      · intro t ht
        obtain ⟨ht,hu⟩ := mem_sdiff.mp ht
        have h₁ : x-t ∈ P := by
          by_contra h
          exact hu (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩))
        have h₂ : y-t ∈ P := by
          by_contra h
          exact hu (mem_union_right _ (mem_filter.mpr ⟨ht,h⟩))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,by simp⟩
      · intro s _ t _ he
        exact sub_right_inj.mp (congrArg Prod.fst he : x-s = x-t)
    have hsub : U ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub] at hr
    omega
  calc
    _ = ∑ _d ∈ D, #B := by simp [D]
    _ ≤ ∑ d ∈ D, 2 * #(reps P d) := sum_le_sum many
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (rep_bound _ _)

private def doubling (k : ℕ) := 16 * k^2 * (16 * k^2)^2

private theorem dense_sub {X Y Z : Finset Point} {k n : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hx : #X = n) (hy : #Y = n) (hz : #Z = n) (he : n^2 ≤ k * edges X Y Z) :
    ∃ H ⊆ X, n ≤ 4*k*#H ∧ #(H-H) ≤ doubling k * #H := by
  obtain ⟨B,hbx,h⟩ := choose_row hn hx hy hz he
  let K := 16*k^2
  let P := popular K Z
  let U := core P B
  have hb : n ≤ 2*k * #B := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith
  have hbpos : 0 < #B := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,mul_zero] at hb
    omega
  have hc : 8 * cost P B ≤ #B^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k^2 by positivity)
    change n^2 + 16*k^2 * cost P B ≤ _ at h
    linarith [Nat.zero_le (n^2)]
  have hu : #B ≤ 2 * #U := core_size hbpos hc
  have hp : #P ≤ K * n := by
    rw [← hz]
    exact pop_size K (by omega)
  refine ⟨U, (filter_subset _ _).trans hbx, ?_, ?_⟩
  · exact hb.trans ((Nat.mul_le_mul_left _ hu).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ hbpos
  calc
    _ ≤ 2 * #P^2 := core_differences P B
    _ ≤ 2 * (K * (2*k * #B))^2 := by gcongr; exact hp.trans (Nat.mul_le_mul_left _ hb)
    _ = 8 * k^2 * K^2 * #B * #B := by ring
    _ ≤ 8 * k^2 * K^2 * (2 * #U) * #B := by gcongr
    _ = _ := by unfold doubling; dsimp [K]; ring

/-- Uniform in the other two sets, even in the absence of geometric hypotheses on them. -/
theorem sparse_sums (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y Z : Finset Point, #X = n → #Y = n → #Z = n →
      ThreeAPFree (X : Set Point) → k * edges X Y Z < n^2 := by
  let δ := triangleRemovalBound (density (doubling k))
  have hd : 0 < δ := triangleRemovalBound_pos (by unfold density; positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * (k : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' X Y Z hx hy hz hap
  by_contra! he
  obtain ⟨U,hU,hsize,hD⟩ := dense_sub hn' hk hx hy hz he
  have hpos : 0 < #U := by
    by_contra! he'
    rw [Nat.eq_zero_of_le_zero he',mul_zero] at hsize
    omega
  have hu : ThreeAPFree (U : Set Point) :=
    fun _ ha _ hb _ hc => hap (hU ha) (hU hb) (hU hc)
  have ht : δ * #U ≤ 1 := ap_bound hu hpos hD
  have hh : (4 : ℝ) * k < (n : ℝ) * δ :=
    (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hs : (n : ℝ) ≤ 4 * (k : ℝ) * #U := by exact_mod_cast hsize
  nlinarith [mul_le_mul_of_nonneg_right hs hd.le, mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ 4 * k by positivity)]

private theorem ap_free {A : Finset Point} (gp : NonTrilinear A) :
    ThreeAPFree (A : Set Point) := by
  intro a ha b hb c hc he
  by_contra hn
  have hbc : b ≠ c := by
    rintro rfl
    exact hn (add_right_cancel he)
  have hac : a ≠ c := by
    rintro rfl
    apply hn
    calc
      _ = (1/2 : ℝ) • (a + a) := by module
      _ = (1/2 : ℝ) • (b + b) := by rw [he]
      _ = _ := by module
  apply gp ha hb hc hn hbc hac
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b-a,?_⟩
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · refine ⟨2,?_⟩
    rw [vadd_eq_add,two_smul]
    linear_combination (norm := abel) he

private theorem image_ap_free {A : Finset Point} (gp : NonTrilinear A)
    {R : Point →+ Point} (hi : Function.Injective R) :
    ThreeAPFree (A.image R : Set Point) := by
  intro a ha b hb c hc he
  obtain ⟨a,ha₀,rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb₀,rfl⟩ := mem_image.mp hb
  obtain ⟨c,hc₀,rfl⟩ := mem_image.mp hc
  rw [← map_add, ← map_add] at he
  exact congrArg R (ap_free gp ha₀ hb₀ hc₀ (hi he))

def Admissible (R : Point →+ Point) :=
  Function.Injective R ∧ Function.Injective (fun x => x - R x)

def partners (A : Finset Point) (R : Point →+ Point) (x : Point) :=
  A.filter fun y => x + R (y-x) ∈ A

private theorem pattern_count (A : Finset Point) {R : Point →+ Point} (hr : Admissible R) :
    (∑ x ∈ A, #(partners A R x)) =
      edges (A.image R) (A.image (fun x => x - R x)) A := by
  rw [edges,sum_image hr.2.injOn]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_image_of_injective (partners A R x) hr.1]
  congr 1
  ext p
  simp only [partners,neighbors,mem_filter,mem_image]
  constructor
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rwa [show R y + (x - R x) = x + R (y-x) by rw [map_sub]; abel]
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨y,⟨hy,by rwa [show x + R (y-x) = R y + (x - R x) by rw [map_sub]; abel]⟩,rfl⟩

/-- Uniform in the transformation, which may change with the set and its size.
Every nonidentity plane rotation and its complement are injective. -/
theorem one_map (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A →
    ∀ R : Point →+ Point, Admissible R → k * (∑ x ∈ A, #(partners A R x)) < n^2 := by
  filter_upwards [sparse_sums k hk] with n hn A hA gp R hr
  rw [pattern_count A hr]
  exact hn _ _ _ ((card_image_of_injective A hr.1).trans hA)
    ((card_image_of_injective A hr.2).trans hA) hA (image_ap_free gp hr.1)

def covered (A : Finset Point) (L : Finset (Point →+ Point)) (x : Point) :=
  (ties A x).filter fun r => ∃ R ∈ L, ∃ y ∈ partners A R x, dist y x = r

private theorem covered_le (A : Finset Point) (L : Finset (Point →+ Point)) (x : Point) :
    #(covered A L x) ≤ ∑ R ∈ L, #(partners A R x) := by
  have sub : covered A L x ⊆ (L.biUnion fun R => partners A R x).image (fun y => dist y x) := by
    intro r hr
    obtain ⟨R,hR,y,hy,he⟩ := (mem_filter.mp hr).2
    exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨R,hR,hy⟩,he⟩
  exact (card_le_card sub).trans (card_image_le.trans card_biUnion_le)

theorem bounded_patterns (m k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A →
    ∀ L : Finset (Point →+ Point), #L ≤ m → (∀ R ∈ L, Admissible R) →
    k * (∑ x ∈ A, ∑ R ∈ L, #(partners A R x)) < n^2 := by
  filter_upwards [one_map ((m+1)*k) (by positivity), eventually_gt_atTop 0]
    with n hn hn' A hA gp L hL had
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (m+1))
  calc
    _ = (m+1)*k * (∑ x ∈ A, ∑ R ∈ L, #(partners A R x)) := by
      rw [mul_assoc]
    _ ≤ #L * n^2 := by
      rw [sum_comm,mul_sum]
      simpa using sum_le_card_nsmul L (fun R => (m+1)*k * ∑ x ∈ A, #(partners A R x)) (n^2)
        (fun R hR => (hn A hA gp R (had R hR)).le)
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem bounded_maps (m k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A →
    ∀ L : Finset (Point →+ Point), #L ≤ m → (∀ R ∈ L, Admissible R) →
    k * (∑ x ∈ A, #(covered A L x)) < n^2 := by
  filter_upwards [bounded_patterns m k hk] with n hn A hA gp L hL had
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => covered_le A L x))
    (hn A hA gp L hL had)

def missed (A : Finset Point) (L : Finset (Point →+ Point)) (x : Point) :=
  ties A x \ covered A L x

/-- Even allowing the family of maps to be chosen after seeing the configuration, one
pin attains the target when the radii missed by this family are credited back. -/
theorem near_one_with_remainder (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → NonTrilinear A → AtMostTwoPerCircle A →
    ∀ L : Finset (Point →+ Point), #L ≤ m → (∀ R ∈ L, Admissible R) →
    ∃ x ∈ A, (1-ε) * n < (distinctDistancesFrom A x : ℝ) + #(missed A L x) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ε)
  have hk' : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  filter_upwards [bounded_maps m k hk', eventually_ge_atTop k] with n hn hn' A hA gp cap L hL had
  have bound := hn A hA gp L hL had
  have hx : ∃ x ∈ A, k * #(covered A L x) < n := by
    by_contra! h
    apply bound.not_ge
    rw [mul_sum]
    simpa [hA,pow_two] using (sum_le_sum h : (∑ _x ∈ A, n) ≤ ∑ x ∈ A, k * #(covered A L x))
  obtain ⟨x,hx,hsmall⟩ := hx
  refine ⟨x,hx,?_⟩
  have hd : distinctDistancesFrom A x + #(missed A L x) + #(covered A L x) + 1 = n := by
    have hc : covered A L x ⊆ ties A x := filter_subset _ _
    rw [missed,add_assoc (distinctDistancesFrom A x),card_sdiff_add_card_eq_card hc,
      deficit cap hx,hA]
  have h₁ : (distinctDistancesFrom A x : ℝ) + #(missed A L x) + #(covered A L x) + 1 = n :=
    by exact_mod_cast hd
  have h₂ : (k : ℝ) * (#(covered A L x) + 1 : ℝ) < 2 * n := by
    exact_mod_cast (show k * (#(covered A L x) + 1) < 2 * n by rw [mul_add,mul_one]; omega)
  have h₃ : (2 : ℝ) < k * ε := (div_lt_iff₀ hε).mp hk
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) k)
  linarith [congrArg (fun z : ℝ => k * z) h₁, mul_lt_mul_of_pos_right h₃
    (show (0 : ℝ) < n by exact_mod_cast hk'.trans_le hn')]

/-- The near-one conclusion for families in which every tie has a witness
among a bounded number of maps. The maps may vary with A. -/
theorem bounded_variant (m : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n →
      InGeneralPosition A → AtMostTwoPerCircle A →
      (∃ L : Finset (Point →+ Point), #L ≤ m ∧ (∀ R ∈ L, Admissible R) ∧
        ∀ x ∈ A, ∀ r ∈ ties A x, ∃ R ∈ L, ∃ y ∈ partners A R x, dist y x = r) →
      ∃ x ∈ A, (1-ε) * n < (distinctDistancesFrom A x : ℝ) := by
  intro ε hε
  filter_upwards [near_one_with_remainder m ε hε] with n hn A hA gp cap cover
  obtain ⟨L,hL,had,hc⟩ := cover
  obtain ⟨x,hx,hd⟩ := hn A hA gp.1 cap L hL had
  have hem : missed A L x = ∅ := sdiff_eq_empty_iff_subset.mpr fun r hr =>
    mem_filter.mpr ⟨hr,hc x hx r hr⟩
  exact ⟨x,hx,by simpa [hem] using hd⟩

end Pin654.Angle
