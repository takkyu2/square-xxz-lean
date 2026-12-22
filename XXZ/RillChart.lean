module

public import XXZ.RillStrain

/-!
# Local horizontal coordinate multiplied by the shear profile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def mild (A : Site L → ℝ) (b : ℝ) := ∀ i : Edge L, |A (tip i) - A i.1| ≤ b

def angle (A V : Site L → ℝ) (c : ℝ) (y : Site L) := (V y+c)*A y

theorem height {V : Site L → ℝ} (hv : chart R x V) (hi : Close R x i.1)
    (hc : |c| ≤ R) : |V (tip i)+c| ≤ 2*(R:ℝ)+1 := by
  obtain ⟨w,hw,he⟩ := hi
  have hh : count (w+step i.2) ≤ R+1 := by
    unfold count at *
    cases i.2 <;> simp [step] <;> omega
  have he' : tip i = x+project L (w+step i.2) := by rw [project_add,← add_assoc,he,tip]
  have ht : |((w+step i.2).1:ℝ)| ≤ R+1 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |(w+step i.2).1| ≤ (R:ℤ)+1 by rw [abs_le]; unfold count at hh; omega)
  rw [he',hv _ hh]
  exact (abs_add_le ..).trans (by linarith)

def loss (R : ℕ) (b : ℝ) := (2*(R:ℝ)+1)*b

theorem local_debit {V : Site L → ℝ} (hv : chart R x V) (hi : Close R x i.1)
    (hc : |c| ≤ R) (hA : mild A b) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : mass ψ = 1)
    (hg : cost ψ g (A i.1) i ≤ a^2) :
    debit ψ (g - Pass.moment (angle A V c)) (stepAt i) ≤ (2*(a+loss R b))^2 := by
  refine debit_close hu ha (by unfold loss; positivity) ?_ hg
  intro σ
  have h₁ : |XY.bit σ i.1 - XY.bit σ (tip i)| ≤ 1 := by
    unfold XY.bit
    split <;> split <;> norm_num
  have h₂ : Pass.drive i σ = (V (tip i)-V i.1)*(XY.bit σ i.1 - XY.bit σ (tip i)) := by
    rw [hv.edge hi,Pass.drive]
    cases i.2 <;> simp
  rw [stepAt,Pass.exchange,h₂,
    show (angle A V c (tip i)-angle A V c i.1)*(XY.bit σ i.1 - XY.bit σ (tip i)) -
      A i.1*((V (tip i)-V i.1)*(XY.bit σ i.1 - XY.bit σ (tip i))) =
      (V (tip i)+c)*(A (tip i)-A i.1)*(XY.bit σ i.1 - XY.bit σ (tip i)) by unfold angle; ring,
    abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    (mul_le_mul (height hv hi hc) (hA i) (abs_nonneg _) (by positivity))

end XY.Square.Rill
