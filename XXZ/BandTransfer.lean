module

public import XXZ.BandClamp
public import XXZ.BandProject
public import XXZ.ResponseRotation

/-!
# Comparing every pair of spatial windows which resolve the same energy scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem tx_low (ht : 0 < p.1) (hn : View d N) (h : Trial d α) (hb : peakTrial d β) :
    Tiny l (fun i => d.fast i *ᵥ (pauliX 0 *ᵥ α i) - tx l N i *ᵥ α i) := by
  have hu : Tiny l (fun i => d.fast i *ᵥ (tx l N i *ᵥ α i) - tx l N i *ᵥ α i) := by
    apply squeeze_zero (fun _ => mass_nonneg _) (fun i => leak_cost d (tx l N) i (α i))
    simpa using (high_zero ht hn h hb).const_mul 2
  have he := (project_ax hn (trial_rate h)).symm
  simpa only [tx,sub_add_sub_cancel] using he.add hu

theorem compare_x {R : ι → ℕ} (ht : 0 < p.1) (hn : View d N) (hr : View d R)
    (h : Trial d α) (hb : peakTrial d β) :
    Tiny l (fun i => tx l N i *ᵥ α i - tx l R i *ᵥ α i) := by
  simpa only [sub_add_sub_cancel] using (tx_low ht hn h hb).symm.add (tx_low ht hr h hb)

theorem quarter_action (v : Wave X) (A : Op X) :
    mass (A *ᵥ Ray.quarter v) = mass (Response.rot A *ᵥ v) := by
  have he : Ray.quarter v = Response.phase X *ᵥ v := by
    funext i
    rw [Response.phase,Time.phases,mulVec_diagonal]
    rfl
  rw [← Pulse.val_square,he,← Pulse.val_post]
  change Pulse.val v (Response.rot (Aᴴ*A)) = _
  rw [map_mul,Response.rot_adj,Pulse.val_square]

theorem quarter_avg (L R : ℕ) : Response.rot (ax (wide L R false)) = ay (wide L R false) := by
  rw [ax,ay,Tower.wide_adj]
  simp only [wide,collective,map_add,Response.rot_smul,map_sum,
    Response.rot_ladder,Response.arm,Upper.signed,Bool.false_eq_true,ite_false,ite_true,
    smul_neg,sum_neg_distrib,← smul_sum]
  module

theorem compare_w {R : ι → ℕ} (ht : 0 < p.1) (hn : View d N) (hr : View d R)
    (h : Trial d α) (hb : peakTrial d β) :
    Tiny l (fun i => ay (avg l N i) *ᵥ α i - ay (avg l R i) *ᵥ α i) := by
  have hh : Trial d (fun i => Ray.quarter (α i)) := by
    constructor
    · simpa only [Ray.quarter_norm] using h.unit
    simpa only [Aim.rotated_cost] using h.low
  have he := compare_x ht hn hr hh hb
  unfold Tiny at *
  refine he.congr fun i => ?_
  simp only [tx,avg,← sub_mulVec,quarter_action,map_sub,quarter_avg]

theorem compare {R : ι → ℕ} (ht : 0 < p.1) (hn : View d N) (hr : View d R)
    (h : Trial d α) (hb : peakTrial d β) :
    Tiny l (fun i => avg l N i *ᵥ α i - avg l R i *ᵥ α i) := by
  have he := ((compare_x ht hn hr h hb).sub ((compare_w ht hn hr h hb).smul Complex.I)).smul (1/2)
  unfold Tiny at *
  refine he.congr fun i => ?_
  congr 1
  simp only [tx,ax,ay,add_mulVec,smul_mulVec,sub_mulVec,smul_sub,smul_smul,Complex.I_mul_I]
  module

end XY.Square.Band
