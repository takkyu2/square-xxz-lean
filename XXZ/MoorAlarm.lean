module

public import XXZ.MoorFamily

/-!
# Choosing the most populated time bands
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


def alarm (p : Layout L N) (T : p.Blocks → J → Times N) (y : ℝ)
    (i : p.Blocks) (u : Story L N) :=
  ∃ k, y ≤ Crown.hits (watch p i (T i k)) u

theorem alarms [Nonempty J] (hw : Gale.law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (T : p.Blocks → J → Times N)
    (hc : ∀ i j, 2*(Real.exp s-1) * intensity t K δ (watch p i (T i j)) ≤ C)
    (he : 729*a + C + Real.log (Fintype.card J) ≤ s*y) :
    Rare (Crown.weight t K δ) Z a (alarm p T y) := by
  have hx (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hz := hw.nn ht hk hd
  apply Dawn.Safe.rare _ hx hz ha
  intro I _ x hv
  let Q := fun (k : I → J) (u : Story L N) => ∀ i, y ≤ Crown.hits (watch p (x i) (T (x i) (k i))) u
  have h (k : I → J) : event (Crown.weight t K δ) (Q k) ≤
      Z * Real.exp ((Fintype.card I:ℝ)*(C-s*y)) :=
    family hw ht hk hd hs hv (fun i => T (x i) (k i)) (fun i => hc _ _) _
  have hg (u : Story L N) (hu : ∀ i, alarm p T y (x i) u) : ∃ k, Q k u := by
    choose k hk using hu
    exact ⟨k,hk⟩
  refine (menu hx hg h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz)
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card I) (α:=ℝ))]

end XY.Square.Moor
