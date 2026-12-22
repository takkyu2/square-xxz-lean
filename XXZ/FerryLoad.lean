module

public import XXZ.FerryBill

/-!
# Linear charge bound without counting the entries into bad cells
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

variable {F : Mark L N → ℝ} {S : Finset q.Blocks}

theorem total (h : M.layer W H f u) (hw : Wide L N M.n R)
    (hp : Sleet.Fits q M.n R) (hb : 0 < R) (hr : R ≤ M.B) (ha : 0 < a)
    (hf : ∀ z, 0 ≤ F z)
    (hs : Supply M.n R M.r.parity u (interesting M W H f u) (red q S) a F) :
    M.load W f u ≤ 108*(M.B:ℝ)^3*H.card + 4*(R:ℝ)^3*S.card + 8/a*∑ z, F z := by
  refine (all_paid h hw hb hr ha hf hs).trans ?_
  simp only [debit,sum_add_distrib,← Finset.mul_sum]
  refine add_le_add (add_le_add ?_ (red_cost hp M.scene.ht M.scene.hb S)) le_rfl
  refine (red_cost M.scene.fine M.scene.ht M.scene.hb _).trans ?_
  have ht : (↑(Dike.around M.p H).card:ℝ) ≤ 27*H.card := by
    exact_mod_cast Dike.around_size M.p H
  linear_combination 4*(M.B:ℝ)^3*ht

end XY.Square.Ferry
