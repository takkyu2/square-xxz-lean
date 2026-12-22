module

public import XXZ.ReelScan

/-!
# The first occupied time and remaining assignment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {w : List (Record L)} {f : ℕ → Option (Record L)}
  {m' : Record L} {α : Fin (m::w).length → ℕ}

theorem Order.head (h : Order (m::w) f (n+1) α) (hf : f 0=some m') :
    α 0=0 ∧ m=m' := by
  obtain ⟨i,hi⟩ := h.only 0 (by omega) _ hf
  have h₀ := h.inc.monotone (show (0 : Fin (m::w).length) ≤ i from Fin.zero_le _)
  have he : α 0=0 := by omega
  have ht := h.hits 0
  rw [he,hf] at ht
  exact ⟨he,(Option.some.inj ht).symm⟩

theorem Order.tail (h : Order (m::w) f (n+1) α) (hf : α 0=0) :
    Order w (f ∘ Nat.succ) n (fun i => α i.succ-1) := by
  have hp (i : Fin w.length) : 0 < α i.succ :=
    hf ▸ h.inc (Fin.succ_pos i)
  refine ⟨fun i j hij => ?_,fun i => ?_,fun i => ?_,?_⟩
  · have := h.inc (Fin.succ_lt_succ_iff.mpr hij)
    have := hp i
    omega
  · have := h.bound i.succ
    have := hp i
    omega
  · rw [Function.comp_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel (hp i),h.hits]
    rfl
  intro i hi m he
  obtain ⟨j,hj⟩ := h.only (i+1) (by omega) _ he
  cases j using Fin.cases with
  | zero => omega
  | succ k => exact ⟨k,by omega⟩

end XY.Square.Reel
