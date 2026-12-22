module

public import XXZ.ReefBill

/-!
# Uniformly rescaled block fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bank

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {A : p.Blocks → Prop} {f : p.Blocks → ℝ} {v : ℝ}

theorem jump_scale (h : ∀ j, (Brook.tally (Brook.jump p f j):ℝ) ≤ s) (a : ℝ) (j : Dir) :
    (Brook.tally (Brook.jump p (fun i => a*f i) j):ℝ) ≤ s := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h j)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hi).2 (congrArg (a*·) he)⟩

theorem scaled (hs : Sound ho (1/2) (1+d) β a N)
    (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n) (hb : 0 < β)
    (hd : 0 ≤ d) (he : Even B) (ha : 0 ≤ a)
    (hv : (Brook.tally A:ℝ) ≤ v) (hj : ∀ j, (Brook.tally (Brook.jump p f j):ℝ) ≤ s)
    (hf : ∀ i, |f i| ≤ 2) (hz : ∀ i, ¬A i → f i = 0) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (Brook.estimate L B a d v s) (fun u => a/2 * Brook.full ho u (dt N*β) (f ∘ loc p)) := by
  have hu (u : Story L N) : a/2 * Brook.full ho u (dt N*β) (f ∘ loc p) =
      Brook.full ho u (dt N*β) ((fun i => a/2 * f i) ∘ loc p) :=
    (full_scale ho u _ _ (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))).symm
  simp_rw [hu]
  refine cell_charge hs hp ht hb hd he ha _ hv (jump_scale hj _) (fun i => ?_) ?_
  · rw [abs_mul,abs_of_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))]
    exact (mul_le_mul_of_nonneg_left (hf i) (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))).trans_eq (div_mul_cancel₀ _ two_ne_zero)
  intro i hi
  rw [hz i hi,mul_zero]

end XY.Square.Bank
