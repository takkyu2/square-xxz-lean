module

public import XXZ.DriveCentral
public import XXZ.DriveStation

/-!
# A local imaginary field minus a neutral square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def score (l : Road (𝒰 : Filter ι) p) (R : ℕ) (a b : ℝ) : Ops l :=
  fun i => a • W 0 - b • quad (wide (l.L i) R false)

theorem score_val (l : Road (𝒰 : Filter ι) p) (R : ℕ) (a b : ℝ) (i v) :
    Pulse.val v (score l R a b i) = a * Pulse.val v (W 0) - b/2 * length l R i v := by
  rw [score,Pulse.val_sub,Pulse.val_scale,Pulse.val_scale,length,size_quad]
  ring

theorem score_bound (l : Road (𝒰 : Filter ι) p) (R : ℕ) (a b : ℝ) : Bound l (score l R a b) :=
  bsub (bscale (P:=fun _ => W 0) ⟨1,Eventually.of_forall fun _ => w_le _⟩ a)
    (bscale (P:=fun i => quad (wide (l.L i) R false)) ⟨2,Eventually.of_forall fun _ => quad_norm ..⟩ b)

theorem score_h (l : Road (𝒰 : Filter ι) p) (R : ℕ) (a b : ℝ) (i) :
    (score l R a b i).IsHermitian :=
  (scaled_h (Ray.W_h _) _).sub (scaled_h (quad_h _) _)

theorem score_comm (hn : Scope l N) (R : ℕ) (a b c : ℝ) :
    Tendsto (fun i => ‖adOp (tx l N i) (centered l (score l R a b) c i)‖) 𝒰 (𝓝 0) := by
  have he := ((hn.ratio 8).const_mul ‖(a:ℂ)‖).add ((hn.ratio 16).const_mul ‖(b:ℂ)‖)
  rw [mul_zero,mul_zero,zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hn.inj] with i hi
  simp only [centered,score,← Complex.coe_smul,ad_sub,ad_smul,
    show adOp (tx l N i) 1 = 0 by simp [adOp],smul_zero,sub_zero]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (comm_w hi _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (comm_quad hi _) (norm_nonneg _))

theorem Face.tx (h : Face l P) (hu : Mild l α) (hz : value l P α = 0)
    (hn : Scope l N) (hc : Tendsto (fun i => ‖adOp (Band.tx l N i) (P i)‖) 𝒰 (𝓝 0)) :
    value l P (fun i => Band.tx l N i *ᵥ α i) = 0 := by
  have hv := tx_mild hn hu
  have he := h.orth hu hz (tx_mild hn hv)
  have ht := real_limit (hv.small.pair (hu.small.tiny hc))
  have hh := he.sub ht
  rw [Complex.zero_re,sub_zero] at hh
  apply Tendsto.limUnder_eq
  refine hh.congr fun i => ?_
  have h₁ : (Band.tx l N i)ᴴ = Band.tx l N i := (ax_h _).eq
  rw [br_adj (Band.tx l N i),h₁,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,br_sub,
    Complex.sub_re,sub_sub_cancel,br_ev]
  rfl

end XY.Square.Drive
