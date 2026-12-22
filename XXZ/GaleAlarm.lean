module

public import XXZ.GaleFamily

/-!
# Simultaneous excess counts allowing a different window in each cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def alarm (p : Layout L N) (T : p.Blocks → J → Times N) (y : ℝ)
    (i : p.Blocks) (u : Story L N) :=
  ∃ k, y ≤ Crown.hits (watch p i (T i k)) u

theorem alarms [Nonempty J] (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (T : p.Blocks → J → Times N) (hh : ∀ i j, inside p i (T i j))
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
    family hw ht hk hd hs hv (fun i => T (x i) (k i)) (fun i => hh _ _) (fun i => hc _ _) _
  have hg (u : Story L N) (hu : ∀ i, alarm p T y (x i) u) : ∃ k, Q k u := by
    choose k hk using hu
    exact ⟨k,hk⟩
  refine (menu hx hg h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz)
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card I) (α:=ℝ))]

omit [NeZero N] in
theorem short_price (hp : Sleet.Fits p n B) (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (j : p.Blocks) (T : Times N) (hg : 1 ≤ y) (hh : y * T.card * δ ≤ 4) :
    2*(Real.exp (Real.log y)-1) * intensity t K δ (watch p j T) ≤ 64*K*B^2 := by
  have hK := lt_trans (by positivity : 0 < 2*t) hk
  rw [Real.exp_log (by linarith)]
  refine (mul_le_mul_of_nonneg_left (price hp j T ht hk hd) (by linarith)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 2*(y-1) ≤ 2*y by linarith) (by positivity)) ?_
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ K*B^2 by positivity)]

end XY.Square.Gale
