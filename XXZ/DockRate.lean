module

public import XXZ.DockHalo

/-!
# Suppressing all coarse cells that contain small defects
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def toll (C : ℝ) := Ridge.dues Region.Move (2*C+2)
def demand (C : ℝ) := pairRate (padRate (padRate (toll C)))

theorem toll_nn (h : 0 ≤ C) : 0 ≤ toll C := by
  have hh : 1 ≤ (Tracks.alphabet Region.Move:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show Tracks.alphabet Region.Move ≠ 0 by
      unfold Tracks.alphabet; positivity)
  unfold toll Ridge.dues Tracks.tax
  linarith [Real.log_nonneg hh]

theorem demand_nn (h : 0 ≤ C) : 0 ≤ demand C :=
  pair_nonneg (pad_nonneg (pad_nonneg (toll_nn h)))

def enough (M : Board L N) (c C : ℝ) :=
  8*Real.exp (-(c*M.B/2))*8^(M.j+M.k) ≤ 1 ∧ demand C+1 ≤ c*M.B/2


theorem price {x z m : ℝ} (hz : 0 ≤ z)
    (h : 8*Real.exp (-(x/2))*z ≤ 1) (hm : m+1 ≤ x/2) :
    m ≤ x/2-Real.exp (x/2-x)*z := by
  rw [show x/2-x = -(x/2) by ring]
  have ht : Real.exp (-(x/2))*z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.exp_pos (-(x/2))).le (by norm_num : (1:ℝ) ≤ 8)) hz).trans h
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ht).trans hm)

theorem route_tower {E : p.Blocks → X → Prop}
    (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (he : Rare w Z s E)
    (t : Tower k p r) (ha : 0 ≤ s) (hx : 8*Real.exp (-(s/2))*8^k ≤ 1)
    (hh : c+1 ≤ s/2) :
    Rare w Z c (fun y x => ∃ i, E i x ∧ t.up i = y) := by
  refine (route hw hz he t.up ((8:ℝ)^k) ?_ (a:=s/2) (by positivity)).restrict hw hz
    (price (by positivity) hx hh) ?_
  · intro A
    refine le_trans ?_ (Nat.cast_le.mpr (Bay.domain_size t A).le |>.trans_eq
      (show ((8^k*A.card:ℕ):ℝ) = (8:ℝ)^k*A.card by push_cast;rfl))
    exact Nat.cast_le.mpr (card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩))
  rintro i x ⟨y,hy,he⟩
  simpa only [mem_image,mem_filter,mem_univ,true_and] using
    (show ∃ j, E j x ∧ t.up j = i from ⟨y,hy,he⟩)

theorem compressed (h : enough M c C) (hc : 0 < c) (hf : frequent M c) :
    Rare M.weight M.norm (demand C) (fun i u => i ∈ Shore.stains M.s M.a (M.trouble u)) := by
  have ht := route_tower M.hw M.hz (E:=fun i u => M.trouble u i) (s:=c*M.B) hf
    (Shore.join M.s M.a) (by positivity) h.1 h.2
  refine ht.restrict M.hw M.hz le_rfl ?_
  intro i u hi
  obtain ⟨x,hx,he⟩ := mem_image.mp hi
  exact ⟨x,(mem_filter.mp hx).2,he⟩

end XY.Square.Dock
