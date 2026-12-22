module

public import XXZ.RaftPaths

/-!
# Paying for a passage out of a good parent
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

theorem earn (D : Tower k p q) (hp : Sleet.Fits p M.n B)
    (hq : Sleet.Fits q M.n (2^k*B)) (hw : Wide L N M.n (2^k*B))
    (ha : 0 ≤ A) (hf : ∀ u U z, 0 ≤ F u U z)
    (hy : x + k*a ≤ y)
    (hc : loc q z ∉ affected D (breaks M p B A x F) a o u)
    {U : Mark L N → Prop} (hU : Admissible M u U)
    (h : Run M.n (2^k*B) M.r.parity u z l)
    (he : Ferry.pass M.r.parity u (fun z => U z ∧ hit M q y u z) z l) :
    ((2:ℝ)^k-27*o)*(A*B) ≤ value M.r.parity u z l (F u U) := by
  let S := sub D (breaks M p B A x F) u (Dike.around q {loc q z})
  have hs : (S.card:ℝ) ≤ 27*o := by exact_mod_cast maxloss hc
  have ht : Ferry.pass M.r.parity u (fun z => U z ∧ hit M p x u z) z l :=
    fun i hi => ⟨(he i hi).1,descend hc (h.local hq hi) (he i hi).2 hy⟩
  refine le_trans ?_ (Tide.reward hp hw h (hf u U) S (a:=A*B) (by positivity) ?_)
  · push_cast
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hs _) (by positivity)
  intro i hi hn j hj hr
  refine le_of_not_gt fun he => hn (sub_mem.mpr ⟨?_,U,hU,_,rfl,j,hr,Ferry.subpass ht hj,he⟩)
  rw [D.at_mark]
  exact within (h.local hq hi)

end XY.Square.Raft
