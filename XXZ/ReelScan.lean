module

public import XXZ.SpoolChange

/-!
# Reading a sequence with idle times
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


variable {w : List (Record L)} {X : Finset (Site L)}
  {f : ℕ → Option (Record L)} {e : Edge L}
  {σ τ η : Config (Site L)} {Q : Config (Site L) → Prop}
  {α : Fin w.length → ℕ}

def scan (f : ℕ → Option (Record L)) : ℕ → List (Record L)
  | 0 => []
  | n+1 => match f 0 with
    | none => scan (f ∘ Nat.succ) n
    | some m => m::scan (f ∘ Nat.succ) n

structure Order (w : List (Record L)) (f : ℕ → Option (Record L)) (n : ℕ)
    (α : Fin w.length → ℕ) : Prop where
  inc : StrictMono α
  bound : ∀ i, α i < n
  hits : ∀ i, f (α i) = some w[i.val]
  only : ∀ i, i < n → ∀ m, f i=some m → ∃ j, α j = i

theorem Order.gap (h : Order w f (n+1) α) (hf : f 0=none) :
    Order w (f ∘ Nat.succ) n (fun i => α i-1) := by
  have hp (i) : 0 < α i := Nat.pos_of_ne_zero fun he => by
    have hh := h.hits i
    rw [he,hf] at hh;contradiction
  refine ⟨fun i j hij => ?_,fun i => ?_,fun i => ?_,?_⟩
  · have := h.inc hij
    have := hp i
    omega
  · have := h.bound i
    have := hp i
    omega
  · rw [Function.comp_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel (hp i),h.hits]
  intro i hi m he
  obtain ⟨j,hj⟩ := h.only (i+1) (by omega) _ he
  exact ⟨j,by omega⟩

end XY.Square.Reel
