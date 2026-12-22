module

public import XXZ.PanelTerms

/-!
# Removing only hops incident to the chosen row or column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {v : RealWave L} {e : Edge L}

def rimInfo (σ : Config (Site L)) : Config (Site L) := fun x =>
  if rim x then σ x else false

def mask (v : RealWave L) (τ : Config (Site L)) : RealWave L := fun σ =>
  if rimInfo σ = τ then v σ else 0

theorem mask_nn (hp : ∀ σ, 0 ≤ v σ) (τ σ) : 0 ≤ mask v τ σ := by
  unfold mask
  split
  · exact hp _
  · exact le_rfl

theorem mask_support (hs : Supported v) (τ) : Supported (mask v τ) := by
  intro σ h
  exact hs σ fun he => h (by simp [mask,he])

theorem mask_frozen (v : RealWave L) (τ) : Frozen (mask v τ) := by
  intro σ ω hσ hω x hx
  have ht : rimInfo σ = rimInfo ω := by
    unfold mask at hσ hω
    split at hσ <;> [skip; contradiction]
    split at hω <;> [skip; contradiction]
    exact Eq.trans (by assumption : rimInfo σ = τ) (by symm; assumption)
  simpa [rimInfo,hx] using congrFun ht x

theorem mask_burden (v : RealWave L) : ∑ τ, burden (mask v τ) = burden v := by
  unfold burden
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [mask,ite_pow,mul_ite]

def onRim (e : Edge L) := rim e.1 ∨ rim (tip e)

theorem same_rim (he : ¬onRim e) (σ : Config (Site L)) :
    rimInfo (switch e σ) = rimInfo σ := by
  funext x
  by_cases hx : rim x
  · have ha : x ≠ e.1 := fun h => he (Or.inl (h ▸ hx))
    have hb : x ≠ tip e := fun h => he (Or.inr (h ▸ hx))
    simp [rimInfo,switch,hx,Equiv.swap_apply_of_ne_of_ne ha hb]
  simp [rimInfo,hx]

theorem mask_flow (v : RealWave L) (he : ¬onRim e) :
    ∑ τ, flow (mask v τ) e = flow v e := by
  unfold flow
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  by_cases hw : e ∈ walls σ
  · simp [fareAt,hw]
  · simp [fareAt,hw,mask,same_rim he,ite_mul]

theorem flow_nn (hp : ∀ σ, 0 ≤ v σ) (e) : 0 ≤ flow v e := by
  apply sum_nonneg
  intro σ _
  apply mul_nonneg (hp _)
  split
  · exact le_rfl
  · exact hp _

def keep (v : RealWave L) (e : Edge L) := if onRim e then 0 else flow v e

theorem keep_bound (hp : ∀ σ, 0 ≤ v σ) (hs : Supported v) :
    ∑ e, keep v e ≤ Csquare/4*burden v := by
  have he := sum_le_sum (s := univ) fun τ _ =>
    frozen_bound (mask_nn hp τ) (mask_support hs τ) (mask_frozen v τ)
  rw [← Finset.mul_sum,mask_burden] at he
  simp_rw [travel_eq] at he
  rw [sum_comm] at he
  refine le_trans (sum_le_sum ?_) he
  intro e _
  unfold keep
  split
  · exact sum_nonneg fun τ _ => flow_nn (mask_nn hp τ) _
  · rename_i hh
    exact (mask_flow v hh).ge

end XY.Square.Walls
