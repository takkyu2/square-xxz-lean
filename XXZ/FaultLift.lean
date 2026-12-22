module

public import XXZ.FaultHop

/-!
# Splitting a wall amplitude into clean waves indexed by their error sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {u w : Height (Edge L)} {p B m : ℝ}

abbrev RealWave (L : ℕ) := Config (Site L) → ℝ

def Supported (v : RealWave L) : Prop := ∀ σ, v σ ≠ 0 → Clean σ

def travel (v : RealWave L) :=
  ∑ σ, v σ * ∑ e : Edge L, if e ∈ walls σ then 0 else v (switch e σ)

def burden (v : RealWave L) := ∑ σ, ((walls σ).card:ℝ) * v σ ^ 2

def strand (u : Height (Edge L)) (R : Index (Edge L)) : RealWave L :=
  fun σ => if best (walls σ ∆ R) = σ then u (walls σ ∆ R) else 0

theorem strand_clean (u : Height (Edge L)) (R : Index (Edge L)) : Supported (strand u R) := by
  intro σ h
  by_cases hs : best (walls σ ∆ R) = σ
  · exact hs ▸ clean _
  · simp [strand,hs] at h

theorem strand_nn (hu : ∀ F, 0 ≤ u F) (R : Index (Edge L)) (σ) : 0 ≤ strand u R σ := by
  unfold strand
  split
  · exact hu _
  · exact le_rfl

theorem restore (F : Index (Edge L)) : walls (best F) ∆ loss F = F := by
  rw [loss,symmDiff_symmDiff_cancel_left]

theorem regroup (u : Height (Edge L)) (f : Index (Edge L) → Config (Site L) → ℝ) :
    ∑ R, ∑ σ, strand u R σ * f R σ = ∑ F, u F * f (loss F) (best F) := by
  rw [sum_comm]
  have he (σ : Config (Site L)) : ∑ R, strand u R σ * f R σ =
      ∑ F, if best F = σ then u F * f (walls σ ∆ F) σ else 0 := by
    let r : Equiv.Perm (Index (Edge L)) := ⟨(walls σ ∆ ·),(walls σ ∆ ·),
      fun _ => symmDiff_symmDiff_cancel_left ..,fun _ => symmDiff_symmDiff_cancel_left ..⟩
    apply Fintype.sum_equiv r
    intro R
    change _ = if best (walls σ ∆ R) = σ then _ else 0
    simp only [strand,ite_mul,zero_mul,show r R = walls σ ∆ R by rfl,symmDiff_symmDiff_cancel_left]
  simp_rw [he]
  rw [sum_comm]
  simp [loss]

def damage (u : Height (Edge L)) := ∑ F, ((loss F).card:ℝ)*u F^2

theorem burden_bound (u : Height (Edge L)) :
    ∑ R, burden (strand u R) ≤ units u + damage u := by
  have he := regroup u (fun R σ => ((walls σ).card:ℝ) * strand u R σ)
  simp only [burden,units,damage,← sum_add_distrib]
  simp only [mul_left_comm (u _) (Nat.cast _ : ℝ),mul_left_comm (strand u _ _) (Nat.cast _ : ℝ),
    ← sq] at he
  rw [he]
  apply sum_le_sum
  intro F _
  have hh : strand u (loss F) (best F) = u F := by simp [strand,restore]
  rw [hh,← add_mul,← sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast best_bound F

def legal (L : ℕ) : Entries (Edge L) := fun e F G =>
  if e ∈ walls (best F) then 0 else
    if walls (switch e (best F)) ∆ loss F = G then
      if best G = switch e (best F) then 1 else 0
    else 0

theorem legal_bill (u : Height (Edge L)) : bill (legal L) u = ∑ R, travel (strand u R) := by
  unfold travel
  rw [regroup u (fun R σ => ∑ e : Edge L, if e ∈ walls σ then 0 else strand u R (switch e σ))]
  apply sum_congr rfl
  intro F _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ walls (best F)
  · simp [legal,he]
  · simp [legal,he,ite_mul,mul_ite,strand]

end XY.Square.Walls
