module

public import XXZ.RouteShape
public import XXZ.WallBoard
public import XY.DiluteEnergy

/-!
# A summable inverse cost on the square torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset Jastrow

variable {L : ℕ} {a : ℝ}

theorem line_add (x y : Coord L) : line (x+y) ≤ line x + line y := by
  have hx := x.val_lt
  have hy := y.val_lt
  unfold line
  rw [ZMod.val_add]
  by_cases h : x.val+y.val < L+3
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem radius_add (x y : Site L) : radius (x+y) ≤ radius x + radius y := by
  simp only [radius,Prod.fst_add,Prod.snd_add]
  have := line_add x.1 y.1
  have := line_add x.2 y.2
  omega

def fare (a : ℝ) (e f : Edge L) := (1+a*radius (e.1-f.1))^4

theorem travel (ha : 0 < a) (L : ℕ) : Travel (fare (L := L) a) := by
  have he (e f g : Edge L) : 1+a*radius (e.1-g.1) ≤
      1+a*radius (e.1-f.1) + a*radius (f.1-g.1) := by
    have hr := radius_add (e.1-f.1) (f.1-g.1)
    rw [sub_add_sub_cancel] at hr
    have h : (radius (e.1-g.1) : ℝ) ≤ radius (e.1-f.1) + (radius (f.1-g.1):ℝ) := by
      exact_mod_cast hr
    nlinarith
  constructor
  · intro x
    simp [fare,radius_zero]
  · intro x y
    exact one_le_pow₀ (by simp; positivity)
  · intro x y
    rw [fare,fare,← neg_sub x.1 y.1,radius_neg]
  · intro x y z
    rw [fare,fare,fare,← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((he x y z).trans ?_) _
    nlinarith [show 0 ≤ a*radius (x.1-y.1)*(a*radius (y.1-z.1)) by positivity]
  · intro x y z
    unfold fare
    have hh := he x y z
    rcases le_total (a*radius (x.1-y.1)) (a*radius (y.1-z.1)) with h|h
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      rw [show (16:ℝ) = 2^4 by norm_num,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      rw [show (16:ℝ) = 2^4 by norm_num,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem near_radius {e f : Edge L} (hf : f ∈ reach boundary e) :
    radius (e.1-f.1) ≤ 2 := by
  have hl (g : Edge L) (x : Site L) (hx : incident g x) : radius (x-g.1) ≤ 1 := by
    rcases hx with rfl|rfl
    · simp [radius_zero]
    · rw [tip,add_sub_cancel_left]
      simpa only [zero_add,radius_zero] using (radius_step (0 : Site L) g.2).2
  have hp (x : Site L) (he : incident e x) (hf : incident f x) : radius (e.1-f.1) ≤ 2 := by
    have hb := radius_add (e.1-x) (x-f.1)
    rw [sub_add_sub_cancel,← neg_sub x e.1,radius_neg] at hb
    exact hb.trans (Nat.add_le_add (hl _ _ he) (hl _ _ hf))
  rcases mem_insert.mp hf with rfl|h
  · simp [radius_zero]
  have hh : incident e f.1 ∨ incident e (tip f) := by have := (mem_filter.mp h).2; tauto
  exact hh.elim (fun h => hp _ h (Or.inl rfl)) (fun h => hp _ h (Or.inr rfl))

theorem footprint (e : Edge L) : (reach boundary e).card ≤ 8 := by
  have hs : reach boundary e ⊆ starAt e.1 ∪ starAt (tip e) := by
    intro f hf
    have hw : incident e f.1 ∨ incident e (tip f) := by
      rcases mem_insert.mp hf with rfl|h
      · exact Or.inl (Or.inl rfl)
      have := (mem_filter.mp h).2
      tauto
    apply mem_union.mpr
    have hz : incident f e.1 ∨ incident f (tip e) := by
      simp only [incident] at *
      grind
    exact hz.imp star_mem star_mem
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (star_bound _) (star_bound _)))

def premium (a : ℝ) := (1+2*a)^64

theorem cap (ha : 0 < a) (e : Edge L) : cost (fare a) (reach boundary e) ≤ premium a := by
  let u := (1+2*a)^4
  have hu : 1 ≤ u := one_le_pow₀ (by linarith)
  have hs (y : Edge L) (hy : y ∈ reach boundary e) : fare a e y ≤ u := by
    have hn : (radius (e.1-y.1):ℝ) ≤ 2 := by exact_mod_cast near_radius hy
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hb := small (travel ha _) e hs hu
  rw [insert_eq_of_mem (show e ∈ reach boundary e from mem_insert_self ..)] at hb
  refine hb.trans ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hu hu) (footprint e)).trans ?_)
  unfold u premium
  rw [← pow_add,← pow_mul]

end XY.Square.Walls.Route
