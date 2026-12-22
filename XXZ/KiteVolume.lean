module

public import XXZ.KiteLab

/-!
# Exact conversion between volume and number of blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable [NeZero n] [NeZero B] {M : Board L N}

omit [NeZero B] in
theorem volume_eq (hl : Lab L N n β d) (hp : Sleet.Fits p n B) :
    β*volume L = size p*B^3 := by
  have hv := congrArg (fun i : ℕ => (i:ℝ)) (Fintype.card_congr (hp.place.perm 0))
  simp only [Facet.Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,volume,Mark] at hv ⊢
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply mul_right_cancel₀ hn.ne'
  unfold size Layout.Blocks Facet.Grid
  rw [mul_right_comm,identity hl]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith only [hv]

omit [NeZero B] in
theorem volume_le (h : Scale L N n B β d a) (hp : Sleet.Fits p n B) :
    volume L ≤ size p := by
  apply le_of_mul_le_mul_left _ h.heat
  rw [volume_eq h.toLab hp,mul_comm β]
  exact mul_le_mul_of_nonneg_left h.tall (by unfold size; positivity)

omit [NeZero n] in
theorem Scale.short (h : Scale L N n B β d a) : 3*probe B a*B ≤ 1/8 := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  unfold probe
  field_simp
  linarith [h.high]

omit [NeZero n] [NeZero B] in
theorem Scale.tempo (h : Scale L N n B β d a) :
    dt N*β*((n*B:ℕ):ℝ) ≤ 2*B := by
  rw [Nat.cast_mul,← mul_assoc,h.exactTime]
  linarith [Nat.cast_nonneg (α:=ℝ) B]

end XY.Square.Kite
