module

public import XXZ.ReelDrive

/-!
# Prepending the original turn to the ordered insertions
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

theorem front {i : ℕ} (hi : i < n) (hf : f i=some m)
    (hm : StrictMono α) (hb : ∀ k, i < α k ∧ α k < n)
    (hh : ∀ k, f (α k)=some w[k.val])
    (ho : ∀ l, l < n → ∀ r, f l=some r → i=l ∨ ∃ k, α k=l) :
    scan f n = m::w := by
  let β : Fin (m::w).length → ℕ := Fin.cons i α
  have h₀ : β 0=i := rfl
  have h₁ (k : Fin w.length) : β k.succ=α k := rfl
  have h : Order (m::w) f n β := by
    constructor
    · intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact (lt_irrefl _ hab).elim
        | succ k => exact (hb k).1
      | succ j =>
        cases b using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) hab).elim
        | succ k => exact hm (Fin.succ_lt_succ_iff.mp hab)
    · intro a;cases a using Fin.cases with
      | zero => exact hi
      | succ k => exact (hb k).2
    · intro a;cases a using Fin.cases with
      | zero => exact hf
      | succ k => exact hh k
    intro l hl r he
    rcases ho l hl r he with he'|⟨k,hk⟩
    · exact ⟨0,h₀.trans he'⟩
    exact ⟨k.succ,(h₁ k).trans hk⟩
  exact h.read

end XY.Square.Reel
