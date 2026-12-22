module

public import XXZ.PanelFreeze

/-!
# Averaging translated cuts without an additive boundary penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {v : RealWave L} {e : Edge L}

def slide (z : Site L) (v : RealWave L) : RealWave L := fun σ => v (actConfig (Equiv.addLeft z) σ)

def moveEdge (z : Site L) : Equiv.Perm (Edge L) :=
  (Equiv.addLeft z).prodCongr (Equiv.refl Bool)

theorem move_head (z : Site L) (e : Edge L) : (moveEdge z e).1 = z + e.1 := rfl

theorem move_tip (z : Site L) (e : Edge L) : tip (moveEdge z e) = z + tip e :=
  add_assoc z e.1 (project L (step e.2))

theorem slide_support (hs : Supported v) (z : Site L) : Supported (slide z v) := by
  intro σ hn e
  obtain ⟨f,rfl⟩ := (moveEdge z).surjective e
  rw [move_head,move_tip]
  exact hs _ hn f

theorem slide_flow (v : RealWave L) (z : Site L) (e : Edge L) :
    flow (slide z v) (moveEdge z e) = flow v e := by
  rw [flow_pair,flow_pair,move_head,move_tip]
  exact congrArg (2 * ·) (move_pair (Equiv.addLeft z) (vect v) _ _)

theorem slide_burden (v : RealWave L) (z : Site L) : burden (slide z v) = burden v := by
  apply Fintype.sum_equiv (actConfig (Equiv.addLeft z))
  intro σ
  rw [wall_number,wall_number,slide]
  congr 1
  symm
  apply Fintype.sum_equiv (moveEdge z)
  intro e
  rw [charge,charge,move_head,move_tip]
  rfl

theorem sum_shift (hp : ∀ σ, 0 ≤ v σ) (hs : Supported v) (z : Site L) :
    ∑ e, (if onRim (moveEdge z e) then 0 else flow v e) ≤ Csquare/4*burden v := by
  have hh := keep_bound (fun σ => show 0 ≤ slide z v σ from hp _) (slide_support hs z)
  rw [slide_burden,← Equiv.sum_comp (moveEdge z)] at hh
  simpa only [keep,slide_flow] using hh

def omitted (e : Edge L) : Finset (Coord L) :=
  { -e.1.1,-e.1.2,-(tip e).1,-(tip e).2 }

theorem omitted_size (e : Edge L) : (omitted e).card ≤ 4 := by
  unfold omitted
  have ht (x y z w : Coord L) : (insert x (insert y (insert z ({w} : Finset (Coord L))))).card ≤ 4 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  exact ht _ _ _ _

theorem avoid (e : Edge L) :
    ((L:ℝ)+3)-4 ≤ ∑ i : Coord L, if onRim (moveEdge (i,i) e) then (0:ℝ) else 1 := by
  let T := (univ \ omitted e)
  have ht : ((L:ℝ)+3)-4 ≤ T.card := by
    have hh : L+3 ≤ T.card + 4 := by
      have hi := omitted_size e
      rw [show T = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
      omega
    linarith [show (L:ℝ)+3 ≤ T.card+4 by exact_mod_cast hh]
  have hi (i : Coord L) : onRim (moveEdge (i,i) e) ↔ i ∈ omitted e := by
    simp only [onRim,move_head,move_tip,rim,Prod.fst_add,Prod.snd_add,add_eq_zero_iff_eq_neg,
      omitted,mem_insert,mem_singleton,or_assoc]
  refine ht.trans_eq ?_
  simp_rw [hi]
  unfold T
  rw [sdiff_eq_filter,← sum_boole]
  simp

theorem panel_estimate (hp : ∀ σ, 0 ≤ v σ) (hs : Supported v) :
    ((L:ℝ)+3-4)*travel v ≤ ((L:ℝ)+3)*(Csquare/4*burden v) := by
  have hh := sum_le_sum (s := univ) fun i : Coord L => fun _ => sum_shift hp hs (i,i)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,sum_comm] at hh
  rw [travel_eq,mul_sum]
  refine le_trans (sum_le_sum ?_) hh
  intro e _
  refine (mul_le_mul_of_nonneg_right (avoid e) (flow_nn hp e)).trans_eq ?_
  simp [sum_mul,ite_mul]

theorem hard_bound {r : ℝ} (hr : Csquare < r) :
    ∀ᶠ L : ℕ in atTop, HardBound L r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4*r/(r-Csquare))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with L hL h₂
  have hm : 4*r ≤ ((L:ℝ)+3)*(r-Csquare) := by
    rw [← div_le_iff₀ (sub_pos.mpr hr)]
    linarith [show (N:ℝ) ≤ L by exact_mod_cast hL]
  have hn : 0 < (L:ℝ)+3-4 := by linarith [show (2:ℝ) ≤ L by exact_mod_cast h₂]
  intro v hp hs
  have hb : 0 ≤ burden v := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_left _ hn
  linarith only [panel_estimate hp hs,mul_le_mul_of_nonneg_right hm hb]

end XY.Square.Walls
