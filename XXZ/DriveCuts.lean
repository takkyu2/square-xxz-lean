module

public import XXZ.DriveEdge

/-!
# Uniform slack at fixed interior parameters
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
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem code_const (d : Clock l) (a : ℝ) : Code d (fun _ v => a*mass v) := by
  have hh (i) : (a • (1 : Op (Site (l.L i)))).IsHermitian := by simp [IsHermitian]
  have hb : Bound l (fun _ => a • 1) :=
    ⟨‖a‖,Eventually.of_forall fun _ => by simp [norm_smul]⟩
  refine (code_static d (C:=0) le_rfl hb hh ?_).eq ?_
  · exact Eventually.of_forall fun _ => by simpa [tilt] using ready_constant a
  exact Eventually.of_forall fun _ v => by rw [Pulse.val_scale,Pulse.val_one]

theorem slack (l : Road F p) (hp : |p.2.1| < 2*p.1) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in F, 2*a ≤ C*(2*(l.z i).1-|(l.z i).2.1|) := by
  have hg := sub_pos.mpr hp
  let C := (2*a+1)/(2*p.1-|p.2.1|)
  refine ⟨C,by unfold C; positivity,?_⟩
  have ht := ((l.close.fst_nhds.const_mul 2).sub l.close.snd_nhds.fst_nhds.abs).const_mul C
  apply ht.eventually (le_mem_nhds _)
  unfold C
  rw [div_mul_cancel₀ _ hg.ne']
  linarith

theorem code_cut (d : Clock l) (hp : |p.2.1| < 2*p.1) (ha : 0 ≤ a)
    (j : Pts l) (o : Bool) :
    Code d (fun i v => -a*Pulse.val v (link (j i) (j i+project (l.L i) (step o)))) := by
  obtain ⟨C,hc,hu⟩ := slack l hp ha
  let A : Ops l := fun i => link (j i) (j i+project (l.L i) (step o))
  have hb : Bound l (fun i => (-a) • A i) := by
    refine ⟨‖-a‖*2,Eventually.of_forall fun _ => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (link_norm _ _) (norm_nonneg _)
  have hh (i) : ((-a) • A i).IsHermitian := by
    rw [← Complex.coe_smul]
    exact herm_scaled (link_h _ _) _
  refine (code_static d hc hb hh (hu.mono fun _ hi => ready_cut _ _ ha hc hi)).eq ?_
  exact Eventually.of_forall fun _ v => Pulse.val_scale _ _ _

end XY.Square.Drive
