module

public import XXZ.QuayHigh

/-!
# Funding a single dyadic comparison uniformly over the permitted range
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} [NeZero B]

theorem flag_cost (h : Split p q) (hp : Sleet.Fits p M.n B)
    (hs : Kite.Scale L N M.n B M.β M.d (tol M.e j))
    (hh : High M.e M.k l) (hb : 2^l ≤ B) (hj : j ≤ 3*l)
    (hk : M.B = 2^(j+1)*B) :
    Priced M.weight M.norm (tiny M.k)
      (credit M.e*(2*(2:ℝ)^j)*(8*(M.d*B^3))) (Kite.flag h (tol M.e j)) := by
  apply from_rare M.hw M.hz (Kite.drift hs hp h)
  have hd := M.scene.shell
  rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ' (2:ℝ) j] at hd
  have ht := payout (e:=M.e) hd
  apply Real.exp_le_exp.mpr
  unfold Kite.rate at ht ⊢
  linarith only [ht,hh.test hb hj,Nat.cast_nonneg (α:=ℝ) M.k]

end XY.Square.Quay
