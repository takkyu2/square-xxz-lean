module

public import XXZ.FacetAlign

/-!
# Local uniqueness and matching of the massive component across adjacent blocks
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

variable {q : X → D} {p : Y → D} {i j : D}

theorem share_same (h : i ≠ j) :
    share (fun f : D → Bool => f i = f j) = 1/2 := by
  have he (f : D → Bool) :
      (@ite ℝ (f i = f j) (Classical.propDecidable _) 1 0) = (1/2)*(1+val (f i)*val (f j)) := by
    cases f i <;> cases f j <;> norm_num [val]
  rw [share_eq]
  refine (congrArg uniform (funext he)).trans ?_
  rw [uniform_scale,uniform_add,uniform_const,orthogonal,ite_eq_right h]
  norm_num

theorem Stable.precise (h : Stable m ε q) (hi : ε < fraction q i) : |fraction q i-m| ≤ ε := by
  obtain ⟨f,hf⟩ := rare_complement ((h.miss i).trans (by norm_num : (1:ℝ)/8 < 1))
  exact (aligned hf hi).2

def Close (ε : ℝ) (q : X → D) (p : Y → D) :=
  share (fun f => ε < |magnet (f ∘ q) - magnet (f ∘ p)|) < 1/16

theorem Stable.same (h : Stable m ε q) (k : Stable m ε p) (hc : Close ε q p)
    (hm : 3*ε < 2*m) (hi : ε < fraction q i) (hj : ε < fraction p j) :
    i = j := by
  by_contra he
  let bad (f : D → Bool) := ε < |magnet (f ∘ q) - magnet (f ∘ p)|
  let eq (f : D → Bool) := f i = f j
  have hh : share (fun f => Facet.miss q m ε i f ∨ Facet.miss p m ε j f ∨ bad f ∨ eq f) < 1 := by
    refine lt_of_le_of_lt (share_or _ _) ?_
    have h₁ := share_or (Facet.miss p m ε j) (fun f => bad f ∨ eq f)
    have h₂ := share_or bad eq
    linarith [h.miss i,k.miss j,show share eq = 1/2 from share_same he,show share bad < 1/16 from hc]
  obtain ⟨f,hf⟩ := rare_complement hh
  simp only [not_or] at hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  have h₅ := (aligned h₁ hi).1
  have h₆ := (aligned h₂ hj).1
  have h₇ := abs_le.mp (le_of_not_gt (show ¬ε < _ from h₃))
  unfold eq at h₄
  cases ha : f i <;> cases hb : f j <;> simp [ha,hb,val] at h₄ h₅ h₆ <;> linarith

theorem Stable.unique (h : Stable m ε q) (hm : 3*ε < 2*m) (he : 0 ≤ ε)
    (hi : ε < fraction q i) (hj : ε < fraction q j) :
    i = j := by
  apply h.same h _ hm hi hj
  simp [Close,share,not_lt_of_ge he]

end XY.Square.Facet
