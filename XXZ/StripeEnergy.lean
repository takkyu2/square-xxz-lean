module

public import XXZ.StripeHop

/-!
# Lifting the exclusion-chain energy to the square lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Blocks Finset
variable {m : ℕ}

def pay (u : Bridge m → ℝ) (σ : Config (Panel m)) (a : Link m) :=
  if σ (tail a) = σ (head a) then 0 else coeff u (σ ∘ swap a)

theorem pay_nn {u : Bridge m → ℝ} (hu : ∀ p, 0 ≤ u p) (σ : Config (Panel m)) (a : Link m) :
    0 ≤ pay u σ a := by
  unfold pay coeff
  split
  · exact le_rfl
  split
  · apply hu
  exact le_rfl

theorem pay_eq (u : Bridge m → ℝ) (a : Link m) :
    2 * pair (pureMoments (wave u)) (tail a) (head a) =
      ∑ p, u p * pay u (drawing p) a := by
  rw [pair_pure,show ∀ z : ℂ, 2*z.re = (z+conj z).re by intro z; simp; ring,
    ← ev_adjoint,← ev_add,ev,Complex.re_sum]
  rw [← coeff_sum u (fun σ r => r * pay u σ a) (by simp)]
  refine sum_congr rfl fun σ _ => ?_
  rw [exchange_action (different a),pay]
  split
  · simp
  simp [wave,swap,← Complex.ofReal_mul]

theorem subsum {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (h : Function.Injective f) {g : J → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ i, g (f i) ≤ ∑ j, g j := by
  rw [← sum_image h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)

theorem along (p : Bridge m) (c : ℝ) (hc : 0 ≤ c)
    (u : Bridge m → ℝ) (hu : ∀ q, u q = c * |slater q.val|) :
    chainEnergy m * u p ≤ ∑ a, pay u (drawing p) a := by
  let S := {s : Step m // slater (edit p.val s) ≠ 0}
  let q (s : S) : Bridge m := ⟨_,edited_legal p s.val s.property⟩
  choose a ha ht using (fun s : S => exchange p (q s) s.val rfl)
  have hi : Function.Injective a := by
    intro i j e
    have hv : q i = q j := drawing_injective (by rw [← ht,← ht,e])
    exact Subtype.ext (edit_injective p (congrArg Subtype.val hv))
  have he (s : S) : pay u (drawing p) (a s) = c * |slater (edit p.val s.val)| := by
    rw [pay,ite_eq_right (ha s),ht,coeff_at,hu]
  apply le_trans _ (subsum a hi (pay_nn (fun k => by rw [hu]; positivity) (drawing p)))
  rw [hu,mul_left_comm]
  simp_rw [he]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  have h₀ : (∑ s : S, |slater (edit p.val s.val)|) =
      ∑ s : Step m, |slater (edit p.val s)| := by
    rw [← sum_subset (s₁ := univ.image (fun s : S => s.val)) (subset_univ _) (by
      intro s _ h
      by_cases hh : slater (edit p.val s) = 0
      · simp [hh]
      exact False.elim (h (mem_image.mpr ⟨⟨s,hh⟩,mem_univ _,rfl⟩))),sum_image]
    exact Subtype.val_injective.injOn
  rw [h₀]
  calc
    _ ≤ |chainEnergy m| * |slater p.val| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = |∑ s, slater (edit p.val s)| := by rw [slater_sum,abs_mul]
    _ ≤ _ := abs_sum_le_sum_abs _ _

theorem normalized (m : ℕ) :
    ∃ u : Bridge m → ℝ, mass (wave u) = 1 ∧ (∀ p, 0 ≤ u p) ∧
      ∀ p, chainEnergy m * u p ≤ ∑ a, pay u (drawing p) a := by
  let D := ∑ p : Bridge m, slater p.val ^ 2
  have hp : 0 < D := by
    have hx : legal (m := m) (fun i => i.val+1) := by
      constructor
      · intro i j hij; simp; exact hij
      intro i; have hi := i.isLt
      change 1 ≤ i.val+1 ∧ i.val+1 ≤ 2*m
      constructor <;> omega
    exact sum_pos' (fun p _ => sq_nonneg _) ⟨⟨_,hx⟩,mem_univ _,sq_pos_of_ne_zero slater_ne⟩
  let c := (Real.sqrt D)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let u (p : Bridge m) := c * |slater p.val|
  refine ⟨u,?_,fun p => mul_nonneg hc (abs_nonneg _),fun p => along p c hc _ (fun _ => rfl)⟩
  rw [wave_mass]
  simp only [u,mul_pow,sq_abs,← mul_sum]
  change (Real.sqrt D)⁻¹ ^ 2 * D = 1
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem trial (m : ℕ) [NeZero m] : ∃ ω, HardSquare ω ∧ 0 < defect ω ∧
    chainEnergy m * defect ω ≤ m * kinetic ω := by
  obtain ⟨u,hm,hu,hg⟩ := normalized m
  let v := wave u
  let ω := avg v
  have hv := wave_positive hu
  have hc : 0 < (Fintype.card (Panel m):ℝ) := by positivity
  have ht (r : Panel m) (b) := pair_positive hv r (origin r + step b)
  have hd : defect ω * (Fintype.card (Panel m):ℝ) = m := defect_count hm
  have hp : 0 < defect ω := pos_of_mul_pos_left (hd.symm ▸ (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)) hc.le
  refine ⟨ω,hard hm,hp,?_⟩
  rw [← hd,show defect ω * (Fintype.card (Panel m):ℝ) * kinetic ω =
    (kinetic ω * (Fintype.card (Panel m):ℝ)) * defect ω by ring]
  apply mul_le_mul_of_nonneg_right _ hp.le
  calc
    _ = ∑ p, u p * (chainEnergy m * u p) := by
      simp_rw [mul_left_comm (u _) (chainEnergy m),← sq]
      rw [← mul_sum,← wave_mass,hm,mul_one]
    _ ≤ ∑ p, ∑ a, u p * pay u (drawing p) a := by
      simp_rw [← mul_sum]
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hg p) (hu p)
    _ = ∑ a : Link m, 2 * pair (pureMoments v) (tail a) (head a) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => (pay_eq _ a).symm
    _ = ∑ a : Link m, 2 * pair (tile v) (origin (tail a)) (origin (tail a) + step false) := by
      refine sum_congr rfl fun a _ => ?_
      have e : origin (tail a) + step false = origin (head a) := by
        ext <;> simp [origin,tail,head,step]
      rw [e,tile_pair]
    _ ≤ ∑ r : Panel m, 2 * pair (tile v) (origin r) (origin r + step false) :=
      subsum tail tail_inj (g := fun r => 2 * pair (tile v) (origin r) (origin r + step false))
        (fun r => mul_nonneg (by norm_num) (ht r false))
    _ ≤ kinetic ω * (Fintype.card (Panel m):ℝ) := by
      unfold ω
      rw [avg_kinetic,div_mul_cancel₀ _ hc.ne']
      exact sum_le_sum fun r _ => single_le_sum (f := fun b => 2 * pair (tile v) (origin r)
        (origin r + step b)) (fun b _ => mul_nonneg (by norm_num) (ht r b)) (mem_univ false)

theorem energy (m : ℕ) [NeZero m] : chainEnergy m ≤ Csquare * m := by
  obtain ⟨ω,hw,hp,he⟩ := trial m
  apply le_of_mul_le_mul_right _ hp
  exact he.trans ((mul_le_mul_of_nonneg_left hw.upper (by positivity : (0:ℝ) ≤ m)).trans_eq
    (by ring))

end XY.Square.Stripe
