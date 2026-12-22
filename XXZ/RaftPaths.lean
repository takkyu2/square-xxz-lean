module

public import XXZ.RaftHalo

/-!
# Losses inside one halo and descent of the pointwise hypothesis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

theorem within {i j : q.Blocks} (hc : Region.Close q i j) : j ∈ Dike.around q {i} :=
  (Dike.around_mem ..).mpr ⟨i,mem_singleton_self _,hc.swap⟩

theorem maxloss {i : q.Blocks} (h : i ∉ affected D P a o u) :
    (sub D P u (Dike.around q {i})).card ≤ 27*o := by
  have hu : (Dike.around q {i}).card ≤ 27 := by simpa using Dike.around_size q {i}
  refine le_trans (small ?_) (Nat.mul_le_mul_right _ hu)
  intro j hj
  obtain ⟨k,hk,hc⟩ := (Dike.around_mem ..).mp hj
  obtain rfl := mem_singleton.mp hk
  exact (unaffected h hc.swap).2

theorem descend (h : loc q z ∉ affected D P a o u)
    (hc : Region.Close q (loc q z) (loc q z')) (hx : hit M q y u z')
    (hy : x + k*a ≤ y) : hit M p x u z' := by
  have hn := (unaffected h hc).1
  unfold hit at *
  by_contra! hv
  exact hn ⟨z',rfl,M.owner u (loc M.p z'),by linarith⟩

end XY.Square.Raft
