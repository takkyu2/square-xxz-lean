module

public import XXZ.PanelCut

/-!
# Density and kinetic forms for a frozen tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Blocks
open scoped Fin.CommRing symmDiff

variable {L : ℕ} {σ : Config (Site L)} {v : RealWave L} {e : Edge L}

theorem panel_mass (v : RealWave L) : mass (panel v) = ∑ σ, v σ ^ 2 := by
  change mass (vect v) = _
  simp [mass,vect]

theorem panel_count (v : RealWave L) :
    rho (avg (panel v)) * volume L = ∑ σ, (countBits σ:ℝ)*v σ^2 := by
  rw [avg_rho]
  change (∑ x, pair (pureMoments (vect v)) x x) / volume L * volume L = _
  rw [div_mul_cancel₀ _ (volume_pos _).ne']
  simp_rw [number_pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [countBits,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  cases σ x <;> simp [vect,deltaBit]

theorem clean_count (h : Clean σ) :
    ((walls σ).card:ℝ) = 4*(volume L/2-(countBits σ:ℝ)) := by
  rw [wall_cost,sum_eq_zero (fun e _ => show double σ e = 0 from ite_eq_right (h e))]
  ring

theorem panel_defect (hn : mass (panel v) = 1) (hs : Supported v) :
    burden v = 4*(defect (avg (panel v))*volume L) := by
  have he : burden v = 4*(volume L/2*mass (panel v) - rho (avg (panel v))*volume L) := by
    rw [panel_count,panel_mass,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    by_cases h : v σ = 0
    · simp [h]
    rw [clean_count (hs _ h)]
    ring
  rw [he,hn,defect]
  ring

def fareAt (v : RealWave L) (e : Edge L) (σ : Config (Site L)) :=
  v σ * (if e ∈ walls σ then 0 else v (switch e σ))

def flow (v : RealWave L) (e : Edge L) := ∑ σ, fareAt v e σ

theorem travel_eq (v : RealWave L) : travel v = ∑ e, flow v e := by
  simp only [travel,flow,fareAt,mul_sum]
  rw [sum_comm]

theorem flow_pair (v : RealWave L) (e : Edge L) :
    flow v e = 2 * pair (pureMoments (vect v)) e.1 (tip e) := by
  rw [pair_pure,show ∀ z : ℂ, 2*z.re = (z+conj z).re by intro z; simp; ring,
    ← ev_adjoint,← ev_add,ev,Complex.re_sum]
  apply sum_congr rfl
  intro σ _
  have hd : e.1 ≠ tip e := neighbor_ne _ _ _
  simp only [exchange_action hd,fareAt,mem_walls]
  split <;> simp [switch,vect,← Complex.ofReal_mul]

theorem flow_zero (hf : Frozen v) (he : rim (tip e)) : flow v e = 0 := by
  apply sum_eq_zero
  intro σ _
  unfold fareAt
  by_cases hn : v σ = 0
  · simp [hn]
  split
  · simp
  · rename_i hw
    have hz : v (switch e σ) = 0 := by
      by_contra hx
      have ht := hf _ _ hn hx _ he
      rw [switch_at hw,ite_eq_left (show incident e (tip e) from Or.inr rfl)] at ht
      simp at ht
    rw [hz,mul_zero]

theorem panel_kinetic (hp : ∀ σ, 0 ≤ v σ) (hf : Frozen v) :
    travel v ≤ kinetic (avg (panel v))*volume L := by
  have hv : positive (panel v) := fun σ => ⟨v σ,hp σ,rfl⟩
  rw [avg_kinetic,travel_eq,Fintype.sum_prod_type]
  let f (x : Site L) a := 2 * pair (tile (panel v)) (origin (place x)) (origin (place x) + step a)
  change _ ≤ (∑ x, ∑ a, f x a) / volume L * volume L
  rw [div_mul_cancel₀ _ (volume_pos _).ne']
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro a _
  unfold f
  by_cases he : high (L+3) (L+3) (origin (place x) + step a) = 0
  · have ht := Blocks.split (L+3) (L+3) (origin (place x) + step a)
    rw [he,neighbor_code,show chunk (L+3) (L+3) 0 = 0 by ext <;> simp [chunk],add_zero] at ht
    rw [← ht,tile_pair,flow_pair]
    exact le_rfl
  rw [flow_zero hf (seam_rim x a he)]
  exact mul_nonneg (by norm_num) (pair_positive hv _ _)

theorem panel_bound (hn : mass (panel v) = 1) (hp : ∀ σ, 0 ≤ v σ)
    (hs : Supported v) (hf : Frozen v) : travel v ≤ Csquare/4*burden v := by
  have hb := mul_le_mul_of_nonneg_right (panel_hard hn hs hf).upper (volume_pos L).le
  rw [panel_defect hn hs]
  linarith only [panel_kinetic hp hf,hb]

theorem frozen_bound (hp : ∀ σ, 0 ≤ v σ)
    (hs : Supported v) (hf : Frozen v) : travel v ≤ Csquare/4*burden v := by
  by_cases he : ∀ σ, v σ = 0
  · simp [travel,burden,he]
  push Not at he
  obtain ⟨τ,hτ⟩ := he
  let D := ∑ σ, v σ ^ 2
  have hd : 0 < D := sum_pos' (fun _ _ => sq_nonneg _) ⟨τ,mem_univ _,sq_pos_of_ne_zero hτ⟩
  let c := (Real.sqrt D)⁻¹
  let w := fun σ => c * v σ
  have hc : 0 < c := by unfold c; positivity
  have hn : mass (panel w) = 1 := by
    rw [panel_mass]
    simp only [w,mul_pow,← Finset.mul_sum]
    change (Real.sqrt D)⁻¹ ^ 2 * D = 1
    rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have hw (σ) (h : w σ ≠ 0) : v σ ≠ 0 := right_ne_zero_of_mul h
  have hb := panel_bound hn (fun σ => mul_nonneg hc.le (hp σ)) (fun σ h => hs σ (hw σ h))
    (fun σ τ h k => hf σ τ (hw σ h) (hw τ k))
  have ht : travel w = c^2*travel v := by
    simp only [travel,Finset.mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun e _ => ?_
    unfold w
    split <;> ring
  have hm : burden w = c^2*burden v := by
    rw [burden,burden,Finset.mul_sum]
    exact sum_congr rfl fun σ _ => by unfold w; ring
  rw [ht,hm,mul_left_comm (Csquare / 4)] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end XY.Square.Walls
