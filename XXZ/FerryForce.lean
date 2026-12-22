module

public import XXZ.FerryScale

/-!
# The selected-loop estimate from a local supply and two moment bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {b x y : ℝ} {S : Story L N → Finset q.Blocks}
  {F : Story L N → Mark L N → ℝ}

theorem force (hw : Wide L N M.n R) (hp : Sleet.Fits q M.n R)
    (hb : 0 < R) (hr : R ≤ M.B) (ha : 0 < a) (hf : ∀ u z, 0 ≤ F u z)
    (hs : ∀ u, M.layer W H f u →
      Supply M.n R M.r.parity u (interesting M W H f u) (red q (S u)) a (F u))
    (hv : 0 ≤ b) (hv' : b ≤ 1)
    (hx : 8*b ≤ x) (hy : 16*b ≤ a*y)
    (hS : M.testOn W H f C (fun u => x*M.d*((R:ℝ)^3*(S u).card)))
    (hF : M.testOn W H f C (fun u => y*M.d*∑ z, F u z)) :
    M.testOn W H f (C+432) (fun u => b*M.d*M.load W f u) := by
  refine Port.half M.hw hS hF ?_
  intro u hu
  have ht := total hu hw hp hb hr ha (hf u) (hs u hu)
  rw [mul_assoc 4] at ht
  have hh := rescale ht ha (by positivity) (sum_nonneg fun z _ => hf u z) hv hv' hx hy
  linarith only [hh,slack (M:=M) (W:=W) (H:=H) (C:=C) (le_refl _)]

end XY.Square.Ferry
