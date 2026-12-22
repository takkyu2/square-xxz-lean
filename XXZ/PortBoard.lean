module

public import XXZ.BayAssign

/-!
# The three layouts used by the charge estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

structure Board (L N : ℕ) [NeZero N] where
  p : Layout L N
  q : Layout L N
  r : Layout L N
  k : ℕ
  j : ℕ
  B : ℕ
  R : ℕ
  n : ℕ
  m : ℝ
  e : ℝ
  d : ℝ
  β : ℝ
  s : Tower k p q
  a : Tower j q r
  G : Tags r
  hm : 2*e < m
  hn : NeZero n
  scene : Scene p q r.parity n B k d β
  scale : Sleet.Fits r n R
  even : Even r.x.width
  high : 4 ≤ r.t.count
  tall : volume L+1 ≤ r.t.count
  eighth : ∃ z : ℕ, B^2 = 8*z
  law : ∑ u : Story L N, Crown.weight (1/2) (1+d) (dt N*β) u ≤ Crown.moment (1/2) (1+d) 0 β L

namespace Board
variable (M : Board L N)

instance : NeZero M.n := M.hn
instance : NeZero M.B := ⟨M.scene.pos.ne'⟩

def mesh := dt N*M.β
def weight := Crown.weight (1/2) (1+M.d) M.mesh (L:=L) (n:=N)
def norm := Crown.moment (1/2) (1+M.d) 0 M.β L

theorem hw (u : Story L N) : 0 ≤ M.weight u :=
  (Crown.weight_pos (by norm_num) (by linarith [M.scene.hd]) (Frost.dtpos M.scene.hb N) u).le

theorem hz : 0 ≤ M.norm := (Crown.moment_pos ..).le
theorem total : ∑ u, M.weight u ≤ M.norm := M.law
end Board

end XY.Square.Port
