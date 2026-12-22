module

public import XXZ.KiteAnchor

/-!
# Deviations from the mean in terms of the anchored differences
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

variable {h : Split p q} {v : Film L N} {j : q.Blocks}

theorem distance [Nonempty I] (z : ℝ) (F : I → ℝ) (i : I) :
    |F i - uniform F| ≤ 2*∑ j, |z-F j| := by
  have he : |z-uniform F| ≤ ∑ j, |z-F j| := by
    have h := uniform_abs (fun j => z-F j)
    rw [uniform_sub,uniform_const] at h
    refine h.trans ((uniform_le (g:=fun _ => ∑ k, |z-F k|) ?_).trans_eq (uniform_const _))
    intro j
    exact single_le_sum (f:=fun k => |z-F k|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hh := single_le_sum (s:=univ) (f:=fun k => |z-F k|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [abs_sub_comm z] at hh
  linarith only [he,hh,abs_sub_le (F i) z (uniform F)]

theorem detected (hp : Sleet.Fits p n B) (h : Split p q)
    (hh : q.hit (fails (octant h) a) j v) :
    a ≤ 2*∑ b, |swing p n B b v (h.down j 0)| := by
  obtain ⟨b,hb⟩ := hh
  have he : magnet (q.view j v) =
      uniform (fun c => magnet (p.view (h.down j c) v)) := by
    rw [magnet,via h.embed]
    exact congrArg uniform (funext fun i => congrArg magnet (child_view h j v i))
  rw [gap,child_view,he] at hb
  simp_rw [test hp h]
  exact hb.le.trans (distance _ (fun c => magnet (p.view (h.down j c) v)) b)

end XY.Square.Kite
