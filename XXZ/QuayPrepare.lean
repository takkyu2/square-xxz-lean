module

public import XXZ.QuayTree

/-!
# Simultaneous availability of the finitely many comparison tests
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

def tests (L N k : ℕ) (β d e : ℝ) :=
  ∀ [NeZero N], ∀ j ≤ k, ∀ ho : 2 ∣ L+3,
    Sleet.Once (1/2) (1+d) β ho N (2^(k-(j+1))) (3*Kite.probe (2^(k-(j+1))) (tol e j)) 64

theorem prepare (L k : ℕ) (hd : 0 < d) (hβ : 0 < β) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, tests L N k β d e := by
  filter_upwards [eventually_all.mpr (fun j : Fin (k+1) =>
    Kite.scale_test hd hβ (show 0 < tol e j by unfold tol; positivity)
      (show (0:ℕ) < 2^(k-(j.val+1)) by positivity) L)] with N hn
  intro _ j hj
  exact hn ⟨j,by omega⟩

variable {l : ℕ}

theorem fit_band (ht : tests L N M.k M.β M.d M.e)
    (he : 0 < M.e) (he' : M.e ≤ 1) (hh : High M.e M.k l)
    (hb : (M.B:ℝ)^3 ≤ M.β) (hm : M.mesh*M.n = 1) : band M l := by
  intro j B hB hj hk
  have hp : 1 ≤ B := le_trans (by positivity : (0:ℕ) < 2^l) hB
  have hs := M.scene.size
  have hc : j+1 ≤ M.k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hs,hk]
    exact Nat.le_mul_of_pos_right _ hp
  have hu : B = 2^(M.k-(j+1)) := by
    apply mul_left_cancel₀ (show (2:ℕ)^(j+1) ≠ 0 by positivity)
    rw [← pow_add,Nat.add_sub_of_le hc,← hs,hk]
  have hf : B ≤ M.B := by rw [hk]; exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨⟨M.scene.hd,M.scene.hb,hm⟩,le_trans (by gcongr) hb,by unfold tol; positivity,
    ?_,?_,?_⟩
  · exact (mul_le_of_le_one_right he.le (pow_le_one₀ (by norm_num) (by norm_num))).trans he'
  · linarith [hh.test hB hj,Nat.cast_nonneg (α:=ℝ) M.k]
  rw [hu]
  exact ht j (by omega)

end XY.Square.Quay
