module

public import XXZ.MastNames

/-!
# An intensity bound independent of the distance to the endpoint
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

def rate := 160*(Real.exp 1-1)

theorem d_le (M : Board L N) : M.d ≤ 4 := by
  have h : 1 ≤ (M.B:ℝ) := by exact_mod_cast M.scene.pos
  exact (le_mul_of_one_le_right M.scene.hd.le (one_le_pow₀ h)).trans M.scene.shell

theorem watch (M : Board L N) (hp : Sleet.Fits p M.n R) (i : p.Blocks) :
    2*(Real.exp 1-1)*Crown.intensity (1/2) (1+M.d) M.mesh (Sun.window p i) ≤
      rate*R^3 := by
  have he : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have hd : 0 < M.mesh := Frost.dtpos M.scene.hb N
  have hg := Gale.price hp i (Sun.allTimes p i) (t:=1/2) (K:=1+M.d)
    (by norm_num) (by linarith [M.scene.hd]) hd
  rw [Sun.all_size hp] at hg
  have hb : M.mesh*(M.n*R:ℕ) ≤ 2*(R:ℝ) := M.scene.ht.duration _
  have hc := mul_le_mul hb (show 1+M.d ≤ 5 by linarith [d_le M])
    (by linarith [M.scene.hd]) (by positivity)
  refine (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(Real.exp 1-1) by positivity)).trans ?_
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (Real.exp 1-1)*R^2 by positivity)]

end XY.Square.Mast
