module

public import XXZ.FacetMass

/-!
# Sign alignment and approximation of the massive component fraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
variable {a m ε : ℝ}

def miss (q : X → D) (m ε : ℝ) (i : D) (f : D → Bool) :=
  outside m ε (f ∘ q) ∨ outside m ε (toggle i f ∘ q)

variable {q : X → D} {i j : D}

theorem Stable.miss (hs : Stable m ε q) (i : D) :
    share (Facet.miss q m ε i) < 1/8 := by
  let p (f : D → Bool) := outside m ε (f ∘ q)
  refine lt_of_le_of_lt (share_or p (p ∘ toggle i)) ?_
  rw [share_comp]
  linarith [show share p < 1/16 from hs]

omit [Fintype D] in
theorem aligned {f : D → Bool} (hg : ¬miss q m ε i f) (hp : ε < fraction q i) :
    m-ε ≤ val (f i) * magnet (f ∘ q) ∧ |fraction q i-m| ≤ ε := by
  have h := le_of_not_gt (show ¬ε < |(|magnet (f ∘ q)| - m)| from (not_or.mp hg).1)
  have k := le_of_not_gt (show ¬ε < |(|magnet (toggle i f ∘ q)| - m)| from (not_or.mp hg).2)
  have hd := magnet_toggle i q f
  cases he : f i
  · rw [he] at hd
    simp only [val,Bool.false_eq_true,ite_false] at hd ⊢
    have ha := flip_aligned k h (p:=fraction q i) (by linarith) hp
    exact ⟨by linarith [ha.2.1],ha.2.2⟩
  rw [he] at hd
  simp only [val,ite_true] at hd ⊢
  have ha := flip_aligned h k (p:=fraction q i) (by linarith) hp
  exact ⟨by linarith [ha.1],ha.2.2⟩

end XY.Square.Facet
