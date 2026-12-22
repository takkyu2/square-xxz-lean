module

public import XXZ.ReelHead

/-!
# Strict assignment reads exactly the intended word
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

theorem Order.read (h : Order w f n α) : scan f n = w := by
  induction n generalizing f w with
  | zero =>
    cases w with
    | nil => rfl
    | cons _ _ => exact (Nat.not_lt_zero _ (h.bound 0)).elim
  | succ n ih =>
    rw [scan]
    cases he : f 0 with
    | none => exact ih (h.gap he)
    | some m =>
      cases w with
      | nil =>
        obtain ⟨i,_⟩ := h.only 0 (by omega) _ he
        exact Fin.elim0 i
      | cons m' w =>
        obtain ⟨ht,rfl⟩ := h.head he
        exact congrArg (List.cons _) (ih (h.tail ht))

theorem single (i : ℕ) (hi : i < n)
    (hm : f i = some m) (ho : ∀ k, k < n → ∀ r, f k=some r → i=k) :
    scan f n = [m] := by
  have h : Order [m] f n (fun _ => i) := by
    refine ⟨fun a b hab => ?_,fun _ => hi,fun k => ?_,fun k hk r he => ⟨0,ho k hk r he⟩⟩
    · exact (ne_of_lt hab (@Subsingleton.elim (Fin 1) _ a b)).elim
    rw [show k=0 from @Subsingleton.elim (Fin 1) _ _ _]
    exact hm
  exact h.read

end XY.Square.Reel
