module

public import XXZ.Sheet.Bath.Products
public import XXZ.Sheet.Bath.Cut

/-!
# Folding an arbitrary physical block

Reindexing the reflected system permits a comparison with a separately
defined wider graph. A uniform two-end correction vanishes in the limit.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection
open scoped Kronecker

variable {ι X Y S T : Type} [Fintype ι] [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
  [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq T]

namespace Slab

theorem move_strip (F : Slab ι X) (G : Slab ι Y) (e : X ≃ Y)
    (hc : move e F.core = G.core) (hp : ∀ b i, move e (F.port b i) = G.port b i)
    (L : Half ι S) (R : Half ι T) :
    move ((Equiv.refl S).prodCongr (e.prodCongr (Equiv.refl T))) (F.strip L R) = G.strip L R := by
  simp only [strip, cap, half, join, map_add, map_sub, map_sum, move_kronecker, map_one,
    move_refl, hc, hp]

theorem reflect (F : Slab ι X) (G : Slab ι Y) (e : Y ≃ X × X)
    (hc : move e G.core = F.doubled.core)
    (hp : ∀ b i, move e (G.port b i) = F.doubled.port b i)
    (L : Half ι S) (R : Half ι T) (hL : Lower L L 0)
    {c : ℝ} (hd : Rayleigh (G.strip R R) (2*c)) : Rayleigh (F.strip L R) c := by
  apply F.comparison L R hL
  rw [← move_strip G F.doubled e hc hp, move_rayleigh]
  exact hd

end Slab

omit [DecidableEq X] in
theorem remove_ends (A : Mat X) (c C : ℝ)
    (h : ∀ k : ℕ, Rayleigh A (c - C / 2^k)) : Rayleigh A c := by
  intro u
  have ht := (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have h' := ((tendsto_const_nhds (x := c)).sub ht).mul_const (u ⬝ᵥ u)
  rw [sub_zero] at h'
  exact le_of_tendsto h' (Eventually.of_forall fun k => h k u)

end SquareBand.Bath
