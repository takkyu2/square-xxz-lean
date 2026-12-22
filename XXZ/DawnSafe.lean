module

public import XXZ.DawnPack

/-!
# Passing from tests on separated sets to unrestricted tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

def Safe (p : Layout L N) (w : X → ℝ) (Z s : ℝ) (E : p.Blocks → X → Prop) :=
  ∀ (I : Type) [Fintype I] (v : I → p.Blocks), Separate p v →
    event w (fun x => ∀ i, E (v i) x) ≤ Z * Real.exp (-(s*(Fintype.card I:ℝ)))

theorem Safe.rare {E : p.Blocks → X → Prop} (h : Safe p w Z (729*s) E)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (hs : 0 ≤ s) :
    Rare w Z s E := by
  intro T
  obtain ⟨S,ht,hf,hc⟩ := pack p T
  have hv : Separate p (fun i : S => i.val) := fun {i j} h =>
    hf _ i.property _ j.property (fun he => h (Subtype.ext he))
  have hh := h S (fun i => i.val) hv
  rw [Fintype.card_coe] at hh
  refine (event_mono hw (fun x hx (i : S) => hx i.val (ht i.property))).trans (hh.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hz
  rw [Real.exp_le_exp]
  have he : (T.card:ℝ) ≤ 729*S.card := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_left he hs]

end XY.Square.Dawn
