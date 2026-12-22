module

public import XXZ.AxisGain

/-!
# Quasi-invariance for the rotated Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

open Real
variable {A : ℝ} {C : ℕ → ℝ} {B : LawSeq}

theorem Controlled.angle (ht : 0 < t) (h : TI ω) (control : Controlled t K ω C A) (y : Site L) (a : Bool) :
    dist (Diag.prob (sampleBox ω L)) (edge L y a) - align (sampleBox ω L) (edge L y a) ≤
      4 * C L / t := by
  apply (le_div_iff₀' ht).mpr
  rw [← score_eq (ensemble_family (sampleBox_mem h.1 _)) t K (2*K)]
  have he := control L 0 (Set.left_mem_Icc.mpr zero_le_one) y a
  have hb (p : Config (Site L) → ℝ) (f : Bool ↪ Site L) : blend 0 p f = p := by
    funext σ
    simp [blend]
  simpa only [hb,mul_zero,add_zero] using he

theorem Controlled.profit (ht : 0 < t) (h : TI ω) (control : Controlled t K ω C A) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (y : Site L) (a : Bool) :
    profit ε (Diag.prob (sampleBox ω L)) (edge L y a) ≤
      (4 * C L + (8*A + 2*scale t K (2*K)) * ε) / t := by
  have hp := sampleBox_mem h.1 L
  have hf := blend_fee (prob_law hp) hε t K (2*K) (edge L y a) (edge L y a)
  have hh := amount_le (ensemble_family hp) ht K (2*K) (edge L y a)
  have he := control L ε hε y a
  unfold score at he hh
  rw [le_div_iff₀' ht,Switch.profit]
  linarith only [he,hh,hf]

theorem Controlled.transfer (ht : 0 < t) (h : TI ω) (control : Controlled t K ω C A)
    (ha : 0 ≤ A) (hvC : Tendsto C atTop (𝓝 0)) (y : ∀ L, Site L) (a : Bool)
    (hk : ∀ L, TestFn (B L))
    (hv : Vanish (fun L => travel (boxLaw ω L) (swaps y a L)) B) : Vanish (boxLaw ω) B := by
  let v (L : ℕ) := expect (travel (boxLaw ω L) (swaps y a L)) (B L)
  have he : Tendsto (fun L => v L + 8 * C L / t) atTop (𝓝 0) := by
    simpa using (show Tendsto v atTop (𝓝 0) from hv).add (((hvC).const_mul 8).div_const t)
  have hs := scale_nonneg t K (2*K)
  refine compare_vanish (2*(8*A+2*scale t K (2*K)) / t + 2) (by positivity)
    (fun L => expect_nonneg (box_prob h.1 L).nonneg (hk L)) he ?_
  intro L δ hδ
  have hd : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hb := compare_expect (box_prob h.1 L) hδ (edge L (y L) a) (hk L)
  have hp := control.profit ht h hd (y L) a
  unfold v boxLaw swaps
  unfold boxLaw at hb
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hb,hp]

theorem Controlled.walk (ht : 0 < t) (h : TI ω) (control : Controlled t K ω C A)
    (ha : 0 ≤ A) (hvC : Tendsto C atTop (𝓝 0)) (y : ∀ L, Site L) (a : Bool) :
    Walk ω (swaps y a) := by
  have hm (L) : Rep (sampleBox ω L) := ensemble_family (sampleBox_mem h.1 L)
  constructor
  · intro k hk hv
    apply Controlled.transfer (B := fun L => k L ∘ swaps y a L) ht h control ha hvC y a (fun L σ => hk L _)
    have he := hv.travel (box_prob h.1) hk (swaps y a)
    unfold Vanish at he ⊢
    apply he.congr' (Eventually.of_forall ?_)
    intro L
    exact travel_pull _ _ _ (swap_twice _)
  · have hd (L) := deviation_test (hm L) (swaps y a L)
    apply Controlled.transfer ht h control ha hvC y a hd
    refine squeeze_zero (fun L => expect_nonneg (travel_nonneg _ _) (hd L))
      (g := fun L => 4 * C L / t) ?_ ?_
    · intro L
      unfold swaps boxLaw
      rw [deviation_weighted (hm L)]
      exact control.angle ht h _ _
    · simpa using ((hvC).const_mul 4).div_const t


theorem connects (h : Best t K s ω) (ht : 0 < t) (hs : 0 ≤ s)
    (f : X ↪ Cell) (a b : Config X) (hab : countBits a = countBits b) :
    ∃ T, Walk ω T ∧ Connects f a b T := by
  obtain ⟨C,A,ha,hc,hg⟩ := controlled h ht hs
  refine walk_config_of h.1.1 (walk_any_of h.1.1 ?_) f a b hab
  intro x e
  apply (hg.walk ht h.1 ha hc (fun L => project L x) e).congr
  exact Eventually.of_forall fun L => by simp only [across,project_add]; rfl

end XY.Square.Switch
