module

public import XXZ.SourcesImag

/-!
# Two analytic continuations along every ray of transverse fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def mean (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :=
  cold (gen_herm p s P X Y)

def moment (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (i : Site L) (b : Bool) :=
  mean p s P X Y (ladder i b)

theorem cold_eq (h : H = G) (a : H.IsHermitian) (b : G.IsHermitian) : cold a = cold b := by
  subst G
  rfl

theorem moment_adj (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (i : Site L) :
    moment p s P X Y i true = conj (moment p s P X Y i false) := by
  simpa [moment,mean,ladder_adj] using cold_adj (gen_herm p s P X Y) (ladder i false)

theorem moment_size (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ)
    (i : Site L) (b : Bool) : ‖moment p s P X Y i b‖ ≤ 1 := by
  apply cold_norm
  intro v hv _
  exact (val_bound v _).trans (by rw [hv,mul_one]; exact Selection.ladder_op_norm ..)

structure Match (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (i : Site L)
    (b : Bool) (G : ℂ → ℂ) : Prop where
  smooth : Smooth 10 G
  real : ∀ u : ℝ, (u:ℂ) ∈ small → G u = moment p s P X (u • Y) i b
  imag : ∀ u : ℝ, |u| < 1/2 → ∀ x v w, Leader (Tether.base p L + realField s P X Y u) x v w →
    G (imaginary u) = (Perron.avg v w (atom i b):ℂ)

theorem analytic_match (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (h : Cone X Y)
    (i : Site L) (b : Bool) : ∃ G, Match p s P X Y i b G := by
  obtain ⟨G,hG,hr,hi⟩ := (drive_tube hp hs P h).smooth i b
  refine ⟨G,hG,?_,fun u hu => hi _ (imag_mem hu) _ (beam_eq p s P X Y u)⟩
  intro u hu
  rw [hr u hu,moment,mean,cold_eq ((drive_beam p s P X Y (u:ℂ)).trans
    (drive_value ..)) _ (gen_herm ..)]

end XY.Square.Sources
