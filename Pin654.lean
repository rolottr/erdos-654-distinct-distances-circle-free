/-
Definitions adapted from Formal Conjectures, commit b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1.
Copyright 2025-2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
-/
import Mathlib

open Finset Filter Classical
noncomputable section

namespace Pin654

abbrev Point := EuclideanSpace ℝ (Fin 2)

def NonTrilinear (A : Set Point) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃z⦄, z ∈ A →
    x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set Point)

def NoFourConcyclic (A : Set Point) : Prop :=
  ∀ T ⊆ A, T.ncard = 4 → ¬ EuclideanGeometry.Cospherical T

def InGeneralPosition (A : Set Point) : Prop :=
  NonTrilinear A ∧ NoFourConcyclic A

def AtMostTwoPerCircle (A : Finset Point) : Prop :=
  ∀ x ∈ A, ∀ r : ℝ, #((A.erase x).filter fun y ↦ dist y x = r) ≤ 2

def distinctDistancesFrom (A : Finset Point) (x : Point) : ℕ :=
  #((A.erase x).image fun y => dist y x)

def Target : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point, #A = n → InGeneralPosition A →
    AtMostTwoPerCircle A → ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

def fiber (A : Finset Point) (x : Point) (r : ℝ) :=
  (A.erase x).filter fun y => dist y x = r

def ties (A : Finset Point) (x : Point) :=
  ((A.erase x).image fun y => dist y x).filter fun r => #(fiber A x r) = 2

variable {A : Finset Point} {x : Point}

theorem deficit (cap : AtMostTwoPerCircle A) (hx : x ∈ A) :
    distinctDistancesFrom A x + #(ties A x) + 1 = #A := by
  let R := (A.erase x).image fun y => dist y x
  have count : #(A.erase x) = ∑ r ∈ R, #(fiber A x r) :=
    card_eq_sum_card_fiberwise (f := fun y => dist y x) (fun _ hy => mem_image_of_mem _ hy)
  have he : ∑ r ∈ R, #(fiber A x r) = ∑ r ∈ R, (1 + if #(fiber A x r) = 2 then 1 else 0 : ℕ) := by
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    have hu : #(fiber A x (dist y x)) ≤ 2 := cap x hx _
    have hl : 0 < #(fiber A x (dist y x)) := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    split <;> omega
  rw [he, sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id] at count
  change #R + #(R.filter fun r => #(fiber A x r) = 2) + 1 = #A
  rw [← count, card_erase_add_one hx]

theorem total_deficit (cap : AtMostTwoPerCircle A) :
    (∑ x ∈ A, distinctDistancesFrom A x) + (∑ x ∈ A, #(ties A x)) + #A = #A ^ 2 := by
  have h := sum_congr (s₁ := A) (s₂ := A) rfl (fun x hx => deficit cap hx)
  simpa [sum_add_distrib, pow_two] using h

private theorem sq (x y : Point) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def gap (x w p : Point) := dist p x ^ 2 - dist p w ^ 2

private theorem level_collinear {x w a b c : Point} (h : x ≠ w)
    (hb : gap x w b = gap x w a) (hc : gap x w c = gap x w a) :
    Collinear ℝ ({a,b,c} : Set Point) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, !₂[w 1 - x 1, x 0 - w 0], ?_⟩
  intro p hp
  have hg : gap x w p = gap x w a := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> first | rfl | exact hb | exact hc
  simp only [gap, sq] at hg
  by_cases hn : w 1 - x 1 = 0
  · have hn' : x 0 - w 0 ≠ 0 := by
      intro hz
      apply h
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hz
      · exact (sub_eq_zero.mp hn).symm
    refine ⟨(p 1 - a 1) / (x 0 - w 0), ?_⟩
    ext i
    fin_cases i <;> simp [hn]
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (p 0 - a 0) * (x 0 - w 0) = 0 by
        rw [sub_eq_zero.mp hn] at hg
        linarith)).resolve_right hn'
    · field_simp
      ring
  · refine ⟨(p 0 - a 0) / (w 1 - x 1), ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp
    · ring
    · linarith

theorem line_cap (gp : InGeneralPosition A) {y z : Point} (hne : y ≠ z) :
    #(A.filter fun u => dist u y = dist u z) ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  have zero : ∀ u ∈ A.filter (fun u => dist u y = dist u z), gap y z u = 0 := by
    intro u hu
    simp [gap, (mem_filter.mp hu).2]
  exact gp.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hc).1 hab hbc hac
    (level_collinear hne ((zero b hb).trans (zero a ha).symm) ((zero c hc).trans (zero a ha).symm))

private theorem affine_gap (x w a b : Point) (t : ℝ) :
    gap a b ((1-t) • x + t • w) = (1-t) * gap a b x + t * gap a b w := by
  simp only [gap, sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem eq_of_gap_zero {a b p : Point} (h : gap a b p = 0) : dist a p = dist b p := by
  rw [gap, sub_eq_zero, dist_comm p a, dist_comm p b] at h
  nlinarith [dist_nonneg (x := a) (y := p), dist_nonneg (x := b) (y := p)]

/-- Two disjoint pairs of a general-position set determine at most one pin in the plane. -/
theorem unique_pin (gp : InGeneralPosition A) {a b c d w : Point}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : dist a x = dist b x) (hx' : dist c x = dist d x)
    (hw : dist a w = dist b w) (hw' : dist c w = dist d w) : w = x := by
  by_contra hne
  have hn : gap a c x - gap a c w ≠ 0 := by
    intro he
    apply gp.1 ha hb hc hab hbc hac
    refine level_collinear (Ne.symm hne) ?_ ?_
    · simp [gap, hx, hw]
    · simp only [gap, dist_comm x a, dist_comm x c, dist_comm w a, dist_comm w c] at he
      unfold gap
      linarith
  let t := gap a c x / (gap a c x - gap a c w)
  let p := (1-t) • x + t • w
  have he : dist a p = dist c p := by
    apply eq_of_gap_zero
    rw [show p = _ from rfl, affine_gap]
    have ht : t * (gap a c x - gap a c w) = gap a c x := div_mul_cancel₀ _ hn
    linarith
  have h₁ : dist a p = dist b p := by
    apply eq_of_gap_zero
    rw [show p = _ from rfl, affine_gap]
    simp [gap, dist_comm x a, dist_comm x b, dist_comm w a, dist_comm w b, hx, hw]
  have h₂ : dist c p = dist d p := by
    apply eq_of_gap_zero
    rw [show p = _ from rfl, affine_gap]
    simp [gap, dist_comm x c, dist_comm x d, dist_comm w c, dist_comm w d, hx', hw']
  refine gp.2 {a,b,c,d} ?_ ?_ ⟨p,dist a p,?_⟩
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · simp [Set.ncard_insert_of_notMem, hab,hcd,hac,had,hbc,hbd]
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> grind

/-- All recoveries use only the seed set, in one simultaneous step. -/
def Generated (A S : Finset Point) : Prop :=
  S ⊆ A ∧ ∀ x ∈ A, x ∉ S → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ c ≠ d ∧ dist a x ≠ dist c x ∧ dist a x = dist b x ∧ dist c x = dist d x ∧
    ∀ w : Point, dist a w = dist b w → dist c w = dist d w → w = x

section Sampling
variable {k : ℕ} [NeZero k]

private def palette (A : Finset Point) (k : ℕ) [NeZero k] : Finset (Point → Fin k) :=
  univ.image fun c : (↥A → Fin k) => fun y => if hy : y ∈ A then c ⟨y,hy⟩ else 0

private theorem mem_palette {f : Point → Fin k} :
    f ∈ palette A k ↔ ∀ y ∉ A, f y = 0 := by
  constructor
  · intro hf
    obtain ⟨c,_,rfl⟩ := mem_image.mp hf
    intro y hy
    simp [hy]
  · intro hf
    refine mem_image.mpr ⟨fun y => f y,mem_univ _,?_⟩
    funext y
    by_cases h : y ∈ A <;> simp [h, hf]

private def repaint (B : Finset Point) (i : Fin k) (f : Point → Fin k) : Point → Fin k :=
  fun y => if y ∈ B then i else f y

omit [NeZero k] in
private theorem count_overwrite {M N : Finset (Point → Fin k)} {B : Finset Point} (i : Fin k)
    (h : ∀ f ∈ M, repaint B i f ∈ N) :
    #M ≤ #N * k ^ #B := by
  let code := fun f : Point → Fin k => (repaint B i f, fun y : ↥B => f y)
  have he : Set.InjOn code (M : Set (Point → Fin k)) := by
    intro f _ g _ heq
    have h₁ : repaint B i f = repaint B i g := congrArg Prod.fst heq
    have h₂ : (fun y : ↥B => f y) = (fun y : ↥B => g y) := congrArg Prod.snd heq
    funext y
    by_cases hy : y ∈ B
    · exact congrFun h₂ ⟨y,hy⟩
    · simpa [repaint,hy] using congrFun h₁ y
  have hh : #M ≤ #(N ×ˢ (univ : Finset (↥B → Fin k))) :=
    card_le_card_of_injOn code (fun f hf => mem_product.mpr ⟨h f hf, mem_univ _⟩) he
  simpa [Fintype.card_fun] using hh

private theorem transpose_count {α β : Type} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) [∀ p q, Decidable (R p q)] :
    (∑ p ∈ P, #(Q.filter fun q => R p q)) = ∑ q ∈ Q, #(P.filter fun p => R p q) := by
  have hh {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
      #(s.filter p) = ∑ i ∈ s, if p i then 1 else 0 := by simp
  simp_rw [hh]
  exact sum_comm

private def complete (A : Finset Point) (x : Point) (f : Point → Fin k) :=
  (ties A x).filter fun r => ∀ y ∈ fiber A x r, f y = 0

private def layer (A : Finset Point) (k : ℕ) [NeZero k] (x : Point) (d : ℕ) :=
  (palette A k).filter fun f => #(complete A x f) ≤ d

private theorem forced {d : ℕ} {r : ℝ} (hr : r ∈ ties A x) {f : Point → Fin k} (hf : f ∈ layer A k x d) :
    let g := repaint (fiber A x r) 0 f
    g ∈ palette A k ∧ r ∈ complete A x g ∧ #(complete A x g) ≤ d+1 := by
  let g := repaint (fiber A x r) 0 f
  obtain ⟨hf,hc⟩ := mem_filter.mp hf
  refine ⟨mem_palette.mpr ?_,mem_filter.mpr ⟨hr,?_⟩,?_⟩
  · intro y hy
    simp [repaint, mem_palette.mp hf y hy]
  · intro y hy
    simp [repaint,hy]
  · have hs : complete A x g ⊆ insert r (complete A x f) := by
      intro s hs
      obtain ⟨hst,hsg⟩ := mem_filter.mp hs
      by_cases h : s = r
      · exact mem_insert.mpr (.inl h)
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨hst, ?_⟩))
      intro y hy
      have hn : y ∉ fiber A x r := fun hy' =>
        h ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2)
      simpa [g,repaint,hn] using hsg y hy
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by omega))

private theorem layer_count (A : Finset Point) (x : Point) (k : ℕ) [NeZero k] (d : ℕ) :
    #(ties A x) * #(layer A k x d) ≤ (d+1) * #(layer A k x (d+1)) * k^2 := by
  let W := layer A k x (d+1)
  calc
    _ = ∑ _r ∈ ties A x, #(layer A k x d) := by simp
    _ ≤ ∑ r ∈ ties A x, #(W.filter fun f => r ∈ complete A x f) * k^2 := by
      refine sum_le_sum fun r hr => ?_
      have h := count_overwrite (M := layer A k x d) (B := fiber A x r)
        (N := W.filter fun f => r ∈ complete A x f) 0 (by
          intro f hf
          obtain ⟨hg,hi,hb⟩ := forced hr hf
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg,hb⟩,hi⟩)
      rwa [(mem_filter.mp hr).2] at h
    _ ≤ _ := by
      rw [← sum_mul, transpose_count (ties A x) W (fun r f => r ∈ complete A x f)]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ ∑ _f ∈ W, (d+1) := by
          refine sum_le_sum fun f hf => ?_
          exact (card_le_card (show (ties A x).filter (fun r => r ∈ complete A x f) ⊆
            complete A x f from fun _ hr => (mem_filter.mp hr).2)).trans (mem_filter.mp hf).2
        _ = (d+1) * #W := by simp [mul_comm]

private theorem bad_budget (hm : 2 * k^3 ≤ #(ties A x)) :
    k * #(layer A k x 1) ≤ #(palette A k) := by
  have hcount : #(ties A x) * #(layer A k x 1) ≤ 2 * #(palette A k) * k^2 :=
    (layer_count A x k 1).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_filter_le _ _)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * k^2 by have := NeZero.pos k; positivity)
  calc
    _ = 2 * k^3 * #(layer A k x 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hm).trans hcount
    _ = _ := by ring

private theorem zero_budget (hx : x ∈ A) :
    k * #((palette A k).filter fun f => f x = 0) ≤ #(palette A k) := by
  let M := (palette A k).filter fun f => f x = 0
  have h : k * #M = #(M ×ˢ (univ : Finset (Fin k))) := by simp [mul_comm]
  rw [h]
  refine card_le_card_of_injOn (fun p => repaint {x} p.2 p.1) ?_ ?_
  · rintro ⟨f,i⟩ hp
    have hf := (mem_filter.mp (mem_product.mp hp).1).1
    apply mem_palette.mpr
    intro y hy
    have hn : y ≠ x := fun e => hy (e.symm ▸ hx)
    simpa [repaint,hn] using mem_palette.mp hf y hy
  · rintro ⟨f,i⟩ hf ⟨g,j⟩ hg he
    have hf' : f x = 0 := (mem_filter.mp (mem_product.mp hf).1).2
    have hg' : g x = 0 := (mem_filter.mp (mem_product.mp hg).1).2
    apply Prod.ext
    · funext y
      by_cases hy : y = x
      · subst y
        exact hf'.trans hg'.symm
      · simpa [repaint,hy] using congrFun he y
    · simpa [repaint] using congrFun he x

private def seed (A : Finset Point) (f : Point → Fin k) :=
  A.filter fun x => f x = 0 ∨ #(complete A x f) ≤ 1

private theorem seed_budget (hm : ∀ x ∈ A, k * #(layer A k x 1) ≤ #(palette A k)) :
    ∃ f ∈ palette A k, k * #(seed A f) ≤ 2 * #A := by
  let P := palette A k
  have hn : P.Nonempty := ⟨fun _ => 0, mem_palette.mpr (by simp)⟩
  apply exists_le_of_sum_le hn
  let R := fun (f : Point → Fin k) (x : Point) => f x = 0 ∨ #(complete A x f) ≤ 1
  change (∑ f ∈ P, k * #(A.filter fun x => R f x)) ≤ ∑ _ ∈ P, 2 * #A
  rw [← mul_sum, transpose_count P A R, mul_sum]
  calc
    _ ≤ ∑ _ ∈ A, 2 * #P := by
      refine sum_le_sum fun x hx => ?_
      have hs : P.filter (fun f => R f x) ⊆ (P.filter fun f => f x = 0) ∪ layer A k x 1 := by
        intro f hf
        obtain ⟨hp,hf⟩ := mem_filter.mp hf
        rcases hf with he | he
        · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
      have hh := Nat.mul_le_mul_left k ((card_le_card hs).trans (card_union_le _ _))
      rw [mul_add] at hh
      exact hh.trans ((Nat.add_le_add (zero_budget hx) (hm x hx)).trans_eq
        (two_mul #P).symm)
    _ = _ := by simp; ring

private theorem read_pair {r : ℝ} {f : Point → Fin k} (hr : r ∈ complete A x f) :
    ∃ a ∈ seed A f, ∃ b ∈ seed A f, a ≠ b ∧ dist a x = r ∧ dist b x = r := by
  obtain ⟨ht,hc⟩ := mem_filter.mp hr
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (mem_filter.mp ht).2
  have hy : ∀ y ∈ fiber A x r, y ∈ seed A f ∧ dist y x = r := by
    intro y hy
    exact ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1,Or.inl (hc y hy)⟩,
      (mem_filter.mp hy).2⟩
  rw [he] at hy
  obtain ⟨ha,ha'⟩ := hy a (by simp)
  obtain ⟨hb,hb'⟩ := hy b (by simp)
  exact ⟨a,ha,b,hb,hab,ha',hb'⟩

private theorem recover (gp : InGeneralPosition A)
    (hm : ∀ x ∈ A, k * #(layer A k x 1) ≤ #(palette A k)) :
    ∃ S, Generated A S ∧ k * #S ≤ 2 * #A := by
  obtain ⟨f,_,hf⟩ := seed_budget hm
  have hs : seed A f ⊆ A := filter_subset _ _
  refine ⟨seed A f, ⟨hs, ?_⟩, hf⟩
  intro x hx ho
  have hn : 1 < #(complete A x f) := lt_of_not_ge fun h =>
    ho (mem_filter.mpr ⟨hx,Or.inr h⟩)
  obtain ⟨r,hr,s,hs',hne⟩ := one_lt_card.mp hn
  obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := read_pair hr
  obtain ⟨c,hc,d,hd,hcd,hc',hd'⟩ := read_pair hs'
  refine ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,by grind,by grind,by grind,?_⟩
  intro w hw hw'
  exact unique_pin gp (hs ha) (hs hb) (hs hc) (hs hd) hab hcd
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hw hw'

theorem reconstruction (gp : InGeneralPosition A) (hm : ∀ x ∈ A, 2 * k^3 ≤ #(ties A x)) :
    ∃ S, Generated A S ∧ k * #S ≤ 2 * #A :=
  recover gp fun x hx => bad_budget (hm x hx)

/-- In each layer the number of paintings at least doubles until the cutoff j. -/
theorem layered_reconstruction (gp : InGeneralPosition A) {j : ℕ} (hj : k ≤ 2^j)
    (hm : ∀ x ∈ A, 2 * k^2 * (j+1) ≤ #(ties A x)) :
    ∃ S, Generated A S ∧ k * #S ≤ 2 * #A := by
  apply recover gp
  intro x hx
  have step (d : ℕ) (hd : d ≤ j) :
      2 * #(layer A k x d) ≤ #(layer A k x (d+1)) := by
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < (d+1)*k^2 by have := NeZero.pos k; positivity)
    calc
      _ = 2*k^2*(d+1) * #(layer A k x d) := by ring
      _ ≤ #(ties A x) * #(layer A k x d) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.succ_le_succ hd)).trans (hm x hx))
      _ ≤ _ := layer_count A x k d
      _ = _ := by ring
  have grow (i : ℕ) (hi : i ≤ j) :
      2^i * #(layer A k x 1) ≤ #(layer A k x (i+1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (step _ hi)
  exact (Nat.mul_le_mul_right _ hj).trans ((grow j le_rfl).trans (card_filter_le _ _))

end Sampling
/-- For every fixed compression factor it suffices to handle sets generated at that factor. -/
theorem target_iff_generated (k : ℕ) [NeZero k] :
    Target ↔ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Point,
      #A = n → InGeneralPosition A → AtMostTwoPerCircle A →
      (∃ S, Generated A S ∧ k * #S ≤ 2 * n) →
      ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn A hA gp cap _
    exact hn A hA gp cap
  intro h ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 * (k : ℝ)^3 + 1) / ε)
  filter_upwards [h ε hε, eventually_ge_atTop N] with n hn hn' A hA gp cap
  by_contra! hfail
  have large : 2 * (k : ℝ)^3 + 1 < (n : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn'))
  have hm : ∀ x ∈ A, 2 * k^3 ≤ #(ties A x) := by
    intro x hx
    have d : (distinctDistancesFrom A x : ℝ) + (#(ties A x) : ℝ) + 1 = n := by
      exact_mod_cast (deficit cap hx).trans hA
    have ht : 2 * (k : ℝ)^3 ≤ #(ties A x) := by linarith [hfail x hx]
    exact_mod_cast ht
  obtain ⟨S,hS,hsize⟩ := reconstruction gp hm
  obtain ⟨x,hx,he⟩ := hn A hA gp cap ⟨S,hS,hA ▸ hsize⟩
  exact (hfail x hx).not_gt he

theorem singleton_witness (p : Point) :
    InGeneralPosition ({p} : Finset Point) ∧ AtMostTwoPerCircle {p} ∧
    distinctDistancesFrom {p} p = 0 ∧ ties {p} p = ∅ := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · simp [NonTrilinear]
  · intro S hs he
    have h := Set.ncard_le_ncard hs (by simp)
    simp [he] at h
  · simp [AtMostTwoPerCircle]
  · simp [distinctDistancesFrom]
  · simp [ties]

end Pin654
