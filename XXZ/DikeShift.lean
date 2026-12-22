module

public import XXZ.DikeIndex

/-!
# A step changes the sampled block for only one offset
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

theorem one_change (q : Facet.Partition N) (i : Fin N) {k : ℕ} (hk : k < q.width)
    (he : Region.index q (i+k • (1:Fin N)) ≠ Region.index q (i+k • (1:Fin N)+1)) :
    residue q i + k + 1 = q.width := by
  rw [add_assoc,← succ_nsmul] at he
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot q.size).surjective i
  rw [residue,Equiv.symm_apply_apply]
  change b.val + k + 1 = q.width
  by_contra h
  rcases lt_or_ge (b.val+k) q.width with ha|ha
  · exact he ((before q a b k ha).trans (before q a b (k+1) (by omega)).symm)
  exact he ((beyond q a b k ha hk.le).trans (beyond q a b (k+1) (by omega) hk).symm)

theorem coord_corner (q : Facet.Partition (L+3)) (i : Coord L) (k : ℕ) (hk : k ≤ q.width) :
    onEdge (Region.index q i) (Region.index q (i+(k:Coord L))) := by
  rw [show (k : Coord L) = k • (1:Coord L) by simp [nsmul_eq_mul]]
  exact corner q i k hk

theorem coord_change (q : Facet.Partition (L+3)) (i : Coord L) {k : ℕ} (hk : k < q.width)
    (he : Region.index q (i+(k:Coord L)) ≠ Region.index q (i+(k:Coord L)+(1:Coord L))) : residue q i + k + 1 = q.width := by
  rw [show (k : Coord L) = k • (1:Coord L) by simp [nsmul_eq_mul]] at he
  exact one_change q i hk he

end XY.Square.Dike
