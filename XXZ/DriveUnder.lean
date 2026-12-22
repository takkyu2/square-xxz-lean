module

public import XXZ.DriveLocal
public import XXZ.DriveCuts

/-!
# One-sided codes with equality on transversely polarized trials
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

def Clear (d : Clock l) (α : Vecs l) :=
  Flat d α ∧ Tiny l (fun i => d.fast i *ᵥ (pauliX 0 *ᵥ α i))

def Under (d : Clock l) (G : ProbeValue l) :=
  ∃ H : ProbeValue l, Code d H ∧ (∀ i v, H i v ≤ G i v) ∧
    ∀ α, Clear d α → Tendsto (fun i => H i (α i) - G i (α i)) 𝒰 (𝓝 0)

variable {G H₁ : ProbeValue l}

theorem under_code (h : Code d G) : Under d G :=
  ⟨_,h,fun _ _ => le_rfl,fun _ _ => by simp⟩

theorem Under.eq (h : Under d G) (he : ∀ i v, G i v = H₁ i v) : Under d H₁ :=
  (show G = H₁ from funext fun i => funext (he i)) ▸ h

theorem Under.add (h : Under d G) (g : Under d H₁) :
    Under d (fun i v => G i v + H₁ i v) := by
  obtain ⟨P,hp,hu,he⟩ := h
  obtain ⟨Q,hq,hv,hf⟩ := g
  refine ⟨_,hp.add hq,fun i v => add_le_add (hu i v) (hv i v),?_⟩
  intro α ha
  have ht := (he _ ha).add (hf _ ha)
  rw [add_zero] at ht
  exact ht.congr fun _ => by ring

theorem under_sum {J : Type} (s : Finset J) (f : J → ProbeValue l)
    (h : ∀ j, Under d (f j)) : Under d (fun i v => ∑ j ∈ s, f j i v) := by
  induction s using Finset.induction_on with
  | empty => simpa using under_code (Kick.empty d)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h _).add ih

theorem filtered_loss (hp : Bound l P) (h : Flat d α)
    (ht : Tiny l (fun i => d.fast i *ᵥ (P i *ᵥ α i))) :
    Tendsto (fun i => Pulse.val (P i *ᵥ α i) (d.fast i)) 𝒰 (𝓝 0) := by
  simpa only [br_ev,Complex.zero_re,Pulse.val] using real_limit ((hp.map h.small).pair ht)

theorem clear_x (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (h : Clear d α) (i : Cell) :
    Tiny l (fun n => d.fast n *ᵥ (px l i n *ᵥ α n)) := by
  have he := fixed_x d ht ha i 0 α h.1
  simpa only [px,Road.loc,project_zero,sub_mulVec,mulVec_sub,sub_add_cancel] using he.add h.2

end XY.Square.Drive
