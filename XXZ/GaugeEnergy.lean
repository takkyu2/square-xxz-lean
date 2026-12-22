module

public import XXZ.GaugeQuad

/-!
# An inequality for the modulus of every transformed eigenvector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

def lengthSq (u : Height ι) := ∑ F, u F ^ 2

def amplitude (w : Height ι) (x : Coeff ι) : Height ι := fun F => ‖x F‖ * w F

variable {x : Coeff ι} {z : ℂ} {h t : ℝ}

theorem Gauge.amp_nn (g : Gauge D w p B) (x : Coeff ι) (F) : 0 ≤ amplitude w x F :=
  mul_nonneg (norm_nonneg _) (g.pos _).le

theorem Gauge.nz (g : Gauge D w p B) (hx : x ≠ 0) :
    0 < lengthSq (amplitude w x) := by
  obtain ⟨F,hF⟩ := Function.ne_iff.mp hx
  have hn : 0 < amplitude w x F := mul_pos (norm_pos_iff.mpr hF) (g.pos _)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨F,mem_univ _,by exact pow_pos hn 2⟩

theorem Gauge.fee_line (g : Gauge D w p B) (x : Coeff ι) (M : ι → Mat ι) (G : Index ι) :
    ‖(x ᵥ* ∑ e, M e) G‖ * w G ≤
      ∑ e, ∑ F, cash w M e F G * amplitude w x F := by
  rw [vecMul_apply,dotProduct]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (g.pos _).le).trans ?_
  rw [Finset.sum_mul,sum_comm (s := (univ : Finset ι))]
  apply sum_le_sum
  intro F _
  rw [col_apply,Matrix.sum_apply,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (norm_nonneg _)) (g.pos _).le).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro e _
  unfold cash fee amplitude
  have := g.pos F
  field_simp
  exact le_rfl

theorem eigen_line (hs : Solution D h t v)
    (he : x ᵥ* shifted D h t v = z • x) (G : Index ι) :
    (h*G.card+(level h v).re - z.re)*‖x G‖ ≤
      t * (‖(x ᵥ* ∑ e, base D e) G‖ + ‖(x ᵥ* ∑ e, error D v e) G‖) := by
  have hr := congrArg (fun M => (x ᵥ* M) G) (residual hs)
  simp only [rest,vecMul_sub,vecMul_smul,vecMul_add,he,vecMul_one,Pi.sub_apply,
    Pi.smul_apply,Pi.add_apply,size,vecMul_diagonal,smul_eq_mul] at hr
  have hx : (((h*G.card:ℝ):ℂ) + level h v - z)*x G =
      (t:ℂ)*((x ᵥ* ∑ e, base D e) G + (x ᵥ* ∑ e, error D v e) G) := by
    push_cast
    linear_combination -hr
  have hn := congrArg norm hx
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.pos.le] at hn
  have hl := Complex.re_le_norm (((h*G.card:ℝ):ℂ) + level h v - z)
  rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hl
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
    (hn.le.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.pos.le))

theorem Gauge.energy (g : Gauge D w p B) (hs : Solution D h t v)
    (he : x ᵥ* shifted D h t v = z • x) :
    let u := amplitude w x
    h * units u + ((level h v).re - z.re) * lengthSq u ≤
      t * (bill (cash w (base D)) u + bill (cash w (error D v)) u) := by
  let u := amplitude w x
  let charge (M : ι → Mat ι) (G : Index ι) := (∑ e, ∑ F, cash w M e F G * u F) * u G
  have hb (M : ι → Mat ι) : bill (cash w M) u = ∑ G, charge M G := by
    simp only [charge,bill,Finset.sum_mul]
    exact interchange (fun e F G => cash w M e F G * u F * u G)
  change h * units u + _ * lengthSq u ≤ t * (bill _ u + bill _ u)
  rw [hb,hb,units,lengthSq,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,
    ← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro G _
  have hl := mul_le_mul_of_nonneg_right (eigen_line hs he G) (g.pos G).le
  rw [mul_assoc,mul_assoc t,add_mul] at hl
  have hr := hl.trans (mul_le_mul_of_nonneg_left
    (add_le_add (g.fee_line x (base D) G) (g.fee_line x (error D v) G)) hs.pos.le)
  have hx := mul_le_mul_of_nonneg_right hr (g.amp_nn x G)
  unfold charge u amplitude
  unfold amplitude at hx
  linarith only [hx]

theorem Gauge.lower (g : Gauge D w p B) (hs : Solution D h t v)
    (hk : 128*t ≤ h) (hc : ∀ e, loadAt (paid w v) D e ≤ 32*(t/h))
    (he : x ᵥ* shifted D h t v = z • x) (hz : x ∅ = 0) :
    let u := amplitude w x
    (h - t*(remain B*(t/h))) * units u + ((level h v).re - z.re) * lengthSq u ≤
      t * bill (cash w (base D)) u := by
  have hu : t/h ≤ 1/128 := by rw [div_le_iff₀ hs.hh]; linarith
  have hb := g.err_bill (u := amplitude w x) (by simp [amplitude,hz]) (div_pos hs.pos hs.hh).le hu hc
  have hy := g.energy hs he
  dsimp only at hy ⊢
  linarith only [hy,mul_le_mul_of_nonneg_left hb hs.pos.le]

end XY.Square.Walls
