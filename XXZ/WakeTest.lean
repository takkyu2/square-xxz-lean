module

public import XXZ.WakeBudget

/-!
# Large cell condition and the tests at each level
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

theorem large_test (h : big l e) (hi : radius l i ≤ B) :
    10^12 ≤ tolerance e i^2*B := by
  have he := sufficient h hi
  have hR := at_least (i+1)
  have hx := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=span i+1))
    (show 0 ≤ 100*rank (i+1) by linarith)
  unfold Kite.rate at he
  linarith

def test (L N i B : ℕ) (β d e : ℝ) :=
  ∀ [NeZero N], ∀ ho : 2 ∣ L+3,
    Sleet.Once (1/2) (1+d) β ho N B (3*Kite.probe B (tolerance e i)) 64

theorem prepare (L i B : ℕ) (hd : 0 < d) (hβ : 0 < β) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ i, ∀ R ≤ B, 0 < R → test L N j R β d e := by
  filter_upwards [eventually_all.mpr (fun j : Fin (i+1) =>
    eventually_all.mpr (fun R : Fin B =>
    Kite.scale_test hd hβ (allowance_pos he j.val) (Nat.succ_pos R.val) L))] with N h
  intro j hj R hr hp
  cases R with
  | zero => omega
  | succ R => exact h ⟨j,by omega⟩ ⟨R,by omega⟩

end XY.Square.Wake
