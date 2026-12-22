module

public import XXZ.ShoreParcel

/-!
# Control of the extremal charge on the actual footprint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {P : p.Blocks → Component u} {θ : Brook.Loop u → Component u}
  {φ : Component u → Bool}

theorem Ground.charge (hG : Ground s a D u G P) (h : Binding ho r D u G θ)
    (hw : W = bulk r (buffered r D)) (he : Even r.x.width) (hf : Even p.x.width)
    (hb : 0 < β) (hx : Ridge.extreme ho u = |particle (dye ho (color u φ 0))|)
    (htie : Coincide s a W f P φ) (hg : Approx s (inside a W) f g) :
    2*β*Ridge.extreme ho u ≤
      Cape.load ho (dt N*β) p (inside a W ∘ s.up) f u (φ ∘ θ) (target q (inside a W) g u) +
      Brook.full ho u (dt N*β) (skin q (inside a W) g fun _ => true) +
      Brook.full ho u (dt N*β) (skin q (inside a W) g g) +
      Brook.full ho u (dt N*β) (Cape.gap p f s (inside a W) g) := by
  have ht := Cape.charge_bound (s:=s) (f:=f) ho (dt N*β) (hG.guard h htie hw hg)
  subst W
  rw [err_identity hf,hG.clipped h he φ,abs_mul,abs_of_pos (Frost.dtpos hb N),abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ)<2),← hx] at ht
  refine le_trans (le_of_eq ?_) ht
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold dt
  field_simp

end XY.Square.Shore
