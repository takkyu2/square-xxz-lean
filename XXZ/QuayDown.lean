module

public import XXZ.QuayState

/-!
# One downward step preserves both the cost and the guarantee
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} [NeZero B]

theorem carry (h : Split p q) (hq : holds M q Q (lower M j)) :
    holds M p (inheritBad h Q (Kite.flag h (tol M.e j))) (lower M (j+1)) := by
  intro u z he ht
  obtain ⟨ha,hb⟩ := not_or.mp he
  have hh := Kite.child h (loc p z) (M.owner u (loc M.p z)) hb
  rw [h.up_loc] at ha hh
  rw [subtract]
  linarith only [hh,hq u z ha ht]

theorem down (h : Split p q) (hp : Sleet.Fits p M.n B)
    (hs : Kite.Scale L N M.n B M.β M.d (tol M.e j))
    (hh : High M.e M.k l) (hb : 2^l ≤ B) (hj : j ≤ 3*l)
    (hk : M.B = 2^(j+1)*B) (hv : Paid (p:=q) M (2*B) j Q) :
    Paid (p:=p) M B (j+1) (inheritBad h Q (Kite.flag h (tol M.e j))) := by
  have hc : (0:ℝ) ≤ credit M.e := by unfold credit; positivity
  have hd := M.scene.hd
  unfold Paid at *
  rw [pow_succ']
  have he : M.d*((2*B:ℕ):ℝ)^3 = 8*(M.d*B^3) := by push_cast; ring
  rw [he] at hv
  exact combine h _ _ hc (one_le_pow₀ (by norm_num)) (Real.exp_pos _).le _
    (by positivity) hv (flag_cost h hp hs hh hb hj hk)

end XY.Square.Quay
