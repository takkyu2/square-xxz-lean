module

public import XXZ.BankScene

/-!
# Fine field cost from internal variation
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

variable {D : ℝ} {A : q.Blocks → Prop} {f : p.Blocks → Bool} {g : q.Blocks → Bool}
  {s : Tower k p q} {S : Finset q.Blocks}

theorem fine_cost (h : Scene p q ho n B k d β) (hg : Approx s A f g)
    (hr : Regular p (A ∘ s.up) f (g ∘ s.up))
    (hD : (Reef.area p (A ∘ s.up) f:ℝ) ≤ D) :
    Meets L N d β (fee L B D) (fun u => (1/(B:ℝ))/2 *
      Brook.full ho u (dt N*β) (patch (p:=p) (A ∘ s.up) f (g ∘ s.up) ∘ loc p)) := by
  let P := fun i => (A ∘ s.up) i ∧ f i ≠ (g ∘ s.up) i
  have hv : (Brook.tally P:ℝ) ≤ 8*B*D := by
    rw [h.size]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ 8*↑(2^k:ℕ)))
    exact_mod_cast hg.volume_le
  have hs : 0 < (B:ℝ) := by exact_mod_cast h.pos
  refine Sleet.Cost.raise (scaled h.sound h.fine h.ht h.hb h.hd.le h.even (by positivity)
    hv (s:=2*D) (fun j => ?_) (patch_le _ _ _) ?_) (Crown.moment_pos ..).le
    (fine_fee ((Nat.cast_nonneg _).trans hD) hs h.shell)
  · exact le_trans (by exact_mod_cast hg.jump_le hr Facet.val j :
      (Brook.tally (Brook.jump p (patch (p:=p) (A ∘ s.up) f (g ∘ s.up)) j):ℝ) ≤ 2*(Reef.area p (A ∘ s.up) f:ℝ))
      (mul_le_mul_of_nonneg_left hD (by norm_num))
  intro i hi
  unfold patch Reef.defect
  split
  · rename_i ha
    have he : f i = (g ∘ s.up) i := byContradiction fun hh => hi ⟨ha,hh⟩
    rw [he,sub_self]
  rfl

end XY.Square.Bank
