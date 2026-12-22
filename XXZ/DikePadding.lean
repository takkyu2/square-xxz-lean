module

public import XXZ.DikeLabel

/-!
# The same corner guarantee with one unit of padding
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

theorem padded (q : Facet.Partition N) {i j : Fin N} (h : Region.near i j)
    {k : ℕ} (hk : 0 < k) (hk' : k < q.width) :
    onEdge (Region.index q i) (Region.index q (j + k • (1:Fin N))) := by
  rcases h with rfl | rfl | rfl
  · exact corner q _ k hk'.le
  · rw [add_right_comm,add_assoc,← succ_nsmul]
    exact corner q _ (k+1) hk'
  cases k with
  | zero => omega
  | succ k =>
    rw [succ_nsmul,← add_assoc,add_right_comm]
    exact corner q _ k (by omega)

theorem padded_coord (q : Facet.Partition (L+3)) (x y : Coord L)
    (h : Region.near (k:=L+3) x y) {k : ℕ} (hk : 0 < k) (hk' : k < q.width) :
    onEdge (Region.index q x) (Region.index q (y + (k:Coord L))) := by
  rw [show (k:Coord L) = k • (1:Coord L) by simp [nsmul_eq_mul]]
  exact padded q h hk hk'

def Nearby (z w : Mark L N) :=
  Region.near z.1 w.1 ∧ Region.near (k:=L+3) z.2.1 w.2.1 ∧
    Region.near (k:=L+3) z.2.2 w.2.2

theorem safe {w : Mark L N} (h : Nearby z w) {u v : ℕ} (hu : 0 < u)
    (hu' : u < p.t.width) (hv : 0 < v) (hv' : v < p.x.width) (hv'' : v < p.y.width) :
    Corner p (loc p z) (loc p (w + Sleet.offset L N u v v)) := by
  rw [offset_eq]
  exact ⟨padded p.t h.1 hu hu',padded_coord p.x _ _ h.2.1 hv hv',
    padded_coord p.y _ _ h.2.2 hv hv''⟩

end XY.Square.Dike
