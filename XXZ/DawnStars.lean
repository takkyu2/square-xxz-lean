module

public import XXZ.DawnTag
public import XXZ.DawnPlace

/-!
# Agreement throughout the neighborhood of one block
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

variable {n B : ℕ} [NeZero n] [NeZero B] {m e : ℝ} {i : p.Blocks}

theorem neighbors (hp : Fits p n B)
    (hn : ∀ j, Close p i j → ¬trouble n B m e p j u) :
    Shines m e (p:=p) (Ice.chosen n B e p) i u := by
  obtain ⟨hg,ht⟩ := share_control hp u i (hn i (self ..))
  refine ⟨by linarith [(abs_le.mp hg).1],ht,?_⟩
  have ha (x y : p.Blocks) (hx : Close p i x) (hy : Close p i y) (d : Dir)
      (h : x+arrow p d = y ∨ y+arrow p d = x) : Ice.chosen n B e p u x = Ice.chosen n B e p u y := by
    rcases h with h|h
    · rw [← h]; exact Ice.agree hp u x (hn _ hx) d
    rw [← h]; exact (Ice.agree hp u y (hn _ hy) d).symm
  intro j hj
  let w : p.Blocks := (j.1,i.2)
  let z : p.Blocks := (j.1,j.2.1,i.2.2)
  have hw : Close p i w := ⟨hj.1,Or.inl rfl,Or.inl rfl⟩
  have hz : Close p i z := ⟨hj.1,hj.2.1,Or.inl rfl⟩
  trans Ice.chosen n B e p u w
  · rcases hj.1 with h|h
    · rw [show w = i from Prod.ext h.symm rfl]
    apply ha _ _ (self ..) hw none
    simpa [w,arrow,Prod.ext_iff] using h
  trans Ice.chosen n B e p u z
  · rcases hj.2.1 with h|h
    · rw [show w = z from Prod.ext rfl (Prod.ext h rfl)]
    apply ha _ _ hw hz (some false)
    simpa [w,z,arrow,Prod.ext_iff] using h
  rcases hj.2.2 with h|h
  · rw [show z = j from Prod.ext rfl (Prod.ext rfl h)]
  apply ha _ _ hz hj (some true)
  simpa [z,arrow,Prod.ext_iff] using h

end XY.Square.Dawn
