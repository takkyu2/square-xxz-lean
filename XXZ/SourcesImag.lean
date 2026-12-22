module

public import XXZ.SourcesDrive

/-!
# Real asymmetric matrix at imaginary transverse tilt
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

def realField (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :=
  s • (s • layer L + tilt P X Y u)

def bill (s : ℝ) (X : κ → ℝ) := s * (s*2 + amount X)

theorem real_size (hs : 0 ≤ s) (P : κ → Site L) (h : Cone X Y) (hu : |u| ≤ 1) :
    Size (realField s P X Y u) 1 (bill s X) :=
  (((layer_size L).smul hs).add (tilt_size P h hu)).smul hs

theorem real_connect (hs : 0 < s) (P : κ → Site L) (h : Cone X Y) (hu : |u| ≤ 1) :
    Connect (realField s P X Y u) := by
  intro σ i
  simp only [realField,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  exact mul_pos hs (add_pos_of_pos_of_nonneg (mul_pos hs (layer_connect L σ i))
    ((tilt_size P h hu).nn _ _))

theorem beam_eq (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    beam (generator p s P X 0) (along s P Y) ((u:ℂ)*Complex.I) =
      embed (Tether.base p L + realField s P X Y u) := by
  rw [drive_beam,drive,realField,map_add,base_embed,embed_smul,map_add,embed_smul,layer_embed,
    tilt_embed]

theorem real_ready (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    Pin.Ready (embed (Tether.base p L + realField s P X Y u)) := by
  rw [← beam_eq,drive_beam]
  exact drive_ready hp hs P X (fun i => by simp)

def imaginary (u : ℝ) := (u:ℂ)*Complex.I

theorem imag_mem (hu : |u| < 1/2) : imaginary u ∈ small := by
  simpa [small,imaginary,norm_mul] using hu

theorem obtain_leader (hp : Zone p.1 p.2.1) (hs : 0 < s) (P : κ → Site L)
    (h : Cone X Y) (hu : |u| < 1/2) :
    ∃ x v w, Leader (Tether.base p L + realField s P X Y u) x v w ∧
      Tether.Data p (bill s X) (fun n => 6^n) v w ∧ Tether.Linked v w := by
  have hu' := hu.le.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hf := real_size hs.le P h hu'
  obtain ⟨x,v,w,hr⟩ := leader (Sources.positive hp.pos.le hf.nn (real_connect hs P h hu'))
  exact ⟨x,v,w,hr,⟨⟨_,_,hf,hr.toRays⟩,(drive_tube hp hs.le P h).budget (imag_mem hu)
    (beam_eq p s P X Y u) hr⟩,read_linked (real_ready hp hs.le P X Y u) hr⟩

end XY.Square.Sources
