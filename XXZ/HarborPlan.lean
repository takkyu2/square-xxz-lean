module

public import XXZ.HarborRisk

/-!
# Reserving connections on a list selected solely by turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {x : I → p.Blocks}
  {Y : Story L N → I → Mark L N} {A : Tags p} {m e : ℝ} {M : ℕ}

def visitsAll (B : Chart b p J) (x : I → p.Blocks) (Y : Story L N → I → Mark L N)
    (u : Story L N) :=
  ∃ k : I → J, (∀ i, B.ok (x i) (k i)) ∧
    ∀ i, ∀ j ∈ B.cells (x i) (k i), Spans b u (atMark u (Y u i)) j

def chooseMask (H : Deck b t K δ a c M) (B : Chart b p J) (x : I → p.Blocks)
    (Y : Story L N → I → Mark L N) (u : Story L N) :=
  if h : visitsAll B x Y u then H.hold (stops B x h.choose) else ∅

omit [Fintype J] in
theorem choose_cost (H : Deck b t K δ a c M) (hs : Samples B l) (hv : Dawn.Separate p x)
    (Y : Story L N → I → Mark L N) (u : Story L N) :
    weak (chooseMask H B x Y u) ∧ fee t K δ (chooseMask H B x Y u) ≤
      (Fintype.card I:ℝ)*l/2 := by
  rw [chooseMask]
  split
  · rename_i he
    refine ⟨H.weak _,(H.budget _).trans ?_⟩
    rw [stop_card hs hv he.choose_spec.1,Nat.cast_mul]
  exact ⟨by simp [weak],by simp [fee]; positivity⟩

def loose (A : Tags p) (x : I → p.Blocks) (Y : Story L N → I → Mark L N)
    (m e δ c : ℝ) (u : Story L N) :=
  light δ c u ∧ ∀ i, Shines m e A (x i) u ∧
    Spans p (Region.turns u) (loopAt u (Y (Region.turns u) i)) (x i) ∧
    atMark u (Y (Region.turns u) i) ≠ A u (x i)

omit [Fintype I] [Fintype J] in
theorem presents (hs : Samples B l) (hu : loose A x Y m e δ c u) :
    visitsAll B x Y (Region.turns u) := by
  choose k h₁ h₂ using fun i => hs.select _ _ _ (hu.2 i).2.1
  exact ⟨k,h₁,h₂⟩

end XY.Square.Harbor
