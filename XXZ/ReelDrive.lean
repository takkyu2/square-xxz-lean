module

public import XXZ.ReelChain

/-!
# Equivalence of histories and word semantics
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

theorem none_rule : rule Q none σ τ ↔ σ=τ :=
  ⟨fun h => h.1, fun h => ⟨h,by simp⟩⟩

theorem bend_rule : rule Q (some (e,true)) σ τ ↔ Helm.bend e σ τ :=
  ⟨fun h => h.1, fun h => ⟨h,by simp⟩⟩

theorem join_rule : rule Q (some (e,false)) σ τ ↔ σ=τ ∧ Q σ :=
  ⟨fun h => ⟨h.1,h.2 _ rfl⟩, fun h => ⟨h.1,fun _ _ => h.2⟩⟩

theorem run_iff : chain Q f n σ τ ↔ Helm.drive Q (scan f n) σ τ := by
  induction n generalizing f σ with
  | zero =>
    rw [scan,Helm.drive]
    constructor
    · rintro ⟨c,rfl,rfl,_⟩; rfl
    rintro rfl
    exact ⟨fun _ => σ,rfl,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rw [more,scan]
    cases he : f 0 with
    | none => simp only [none_rule,ih,exists_eq_left']
    | some m =>
      rcases m with ⟨e,_|_⟩
      · simp only [join_rule,ih,Helm.drive,and_assoc,exists_eq_left']
      simp only [bend_rule,ih,Helm.drive]

end XY.Square.Reel
