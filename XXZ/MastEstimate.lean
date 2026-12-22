module

public import XXZ.MastLimit

/-!
# Comparing a long passage with the moments at the intermediate width
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

theorem estimate {a b x y r R d P Q : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hx : b ≤ x) (hy : b ≤ a*y)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hh : a*R ≤ P+a*r*Q) :
    b*d*R ≤ y*d*P + x*d*(r^3*Q) := by
  have he : b*r ≤ x*r^3 := calc
    _ ≤ x*r := mul_le_mul_of_nonneg_right hx (by linarith)
    _ ≤ x*r^3 := mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ (3:ℕ))) (hb.trans hx)
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ b*d by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ a*d*Q by positivity),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ d*P by positivity)]

theorem earn_nn (D : Stock M) (A : Finset M.r.Blocks) (u : Story L N) :
    0 ≤ proceeds D A u := sum_nonneg fun _ _ => D.nn ..

end XY.Square.Mast
