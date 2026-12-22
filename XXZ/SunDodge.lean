module

public import XXZ.SunPick

/-!
# Summation over all candidate turns after the reserve estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

theorem entropy {l M : ℕ} (hz : 0 ≤ Z) (hi : 1 ≤ y)
    (he : 729*s + 1 + Real.log (choices B) ≤ Harbor.chance a M * l/2) :
    2*Z*Real.exp (y*Real.log (choices B) + -(Harbor.chance a M*(y*l/2))) ≤
      Z * Real.exp (-(729*s*y)) := by
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hz
  have hx : (2:ℝ) ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ y by linarith)]

variable {A : Tags p} {b : Layout L N} {m e : ℝ} {l M : ℕ}

theorem dodge [NeZero B] (H : Deck b t K δ a c M)
    (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hl : 1 ≤ l) (hm : 2*e < m) (hp : Sleet.Fits p n B)
    (hw : Gale.law t K δ L N Z)
    (hh : Dawn.Collection H.R (Crown.weight t K δ) Z 20000 l A)
    (hf : Rare (Crown.weight t K δ) Z (500*l) (fault m e A))
    (hn : 0 ≤ s) (he : 729*s + 1 + Real.log (choices B) ≤ Harbor.chance a M * l/2) :
    Rare (Crown.weight t K δ) Z s (escape A B m e δ c) := by
  have hz := hw.nn ht hk hd
  have hw' (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  apply Dawn.Safe.rare _ hw' hz hn
  intro I _ x hv
  cases isEmpty_or_nonempty I with
  | inl h => simpa [event,show Fintype.card I = 0 from Fintype.card_eq_zero] using
      (show ∑ u : Story L N, Crown.weight t K δ u ≤ Z from hw)
  | inr h =>
    have hb := NeZero.pos B
    have hB : Nonempty (Fin (choices B)) :=
      Fin.pos_iff_nonempty.mp (by unfold choices; positivity)
    let T := fun (k : I → Fin (choices B)) => loose A x (pick p x k) m e δ c
    have hc (k : I → Fin (choices B)) :
        event (Crown.weight t K δ) (T k) ≤ 2*Z*Real.exp (-(Harbor.chance a M*((Fintype.card I:ℝ)*l/2))) := by
      rw [mul_assoc]
      exact loose_bound H ht hk hd hs ha hl hm hv hw hh hf _
    refine (menu hw' (fun _ h => any_many hp x h) hc).trans ?_
    rw [Fintype.card_fin]
    exact entropy hz (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)) he

end XY.Square.Sun
