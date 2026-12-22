module

public import XXZ.FacetToggle

/-!
# A large sign class follows from a lower tail bound for the absolute magnetization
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

def outside (m ε : ℝ) (v : X → Bool) := ε < |(|magnet v| - m)|

def Stable (m ε : ℝ) (q : X → D) :=
  share (fun f => outside m ε (f ∘ q)) < 1/16

theorem Stable.large [Nonempty X] {q : X → D} (hs : Stable m ε q)
    (he : 0 ≤ m-ε) (hm : a ≤ (m-ε)^2/2) (ha : 0 < a) :
    ∃ i : D, a ≤ fraction q i := by
  let W (f : D → Bool) := if outside m ε (f ∘ q) then (1:ℝ) else 0
  have hl (f : D → Bool) : 2*a*(1-W f) ≤ magnet (f ∘ q)^2 := by
    unfold W
    split
    · simpa using sq_nonneg (magnet (f ∘ q))
    rename_i hf
    have h := (abs_le.mp (le_of_not_gt (show ¬ε < |(|magnet (f ∘ q)| - m)| from hf))).1
    have hv := pow_le_pow_left₀ he (show m-ε ≤ |magnet (f ∘ q)| by linarith) 2
    rw [sq_abs] at hv
    linarith
  have hh := uniform_le hl
  rw [uniform_scale,uniform_sub,uniform_const,variance] at hh
  have hw : uniform W < 1/16 := hs
  by_contra! h
  have hu := uniform_le (fun x => (h (q x)).le)
  rw [uniform_const] at hu
  nlinarith

theorem flip_aligned {z y p : ℝ} (hz : |(|z| - m)| ≤ ε) (hy : |(|y| - m)| ≤ ε)
    (hd : z-y = 2*p) (hp : ε < p) :
    m-ε ≤ z ∧ m-ε ≤ -y ∧ |p-m| ≤ ε := by
  rcases abs_le.mp hz with ⟨h₁,h₂⟩
  rcases abs_le.mp hy with ⟨h₃,h₄⟩
  rw [abs_le]
  rcases le_total 0 z with h|h <;> rcases le_total 0 y with k|k
  · rw [abs_of_nonneg h] at h₁ h₂
    rw [abs_of_nonneg k] at h₃ h₄
    exfalso; linarith
  · rw [abs_of_nonneg h] at h₁ h₂
    rw [abs_of_nonpos k] at h₃ h₄
    constructor
    · linarith
    exact ⟨by linarith,by constructor <;> linarith⟩
  · rw [abs_of_nonpos h] at h₁ h₂
    rw [abs_of_nonneg k] at h₃ h₄
    exfalso; linarith
  · rw [abs_of_nonpos h] at h₁ h₂
    rw [abs_of_nonpos k] at h₃ h₄
    exfalso; linarith

end XY.Square.Facet
