module

public import XXZ.SparAnchor

/-!
# Probability of missing each prescribed turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {H : ℕ} {m : I → Record L} {T : I → Finset (Fin N)}
  {M : Board L N}

def avoid (m : I → Record L) (T : I → Finset (Fin N)) (S : Finset I) (u : Story L N) :=
  ∀ j ∈ S, Harbor.emptyAt (m j) (T j) u

omit [NeZero N] [Fintype I] in
theorem allowed {S : Finset I} {j : I} (hi : i ∈ T j) (hj : j ∉ S)
    (hd : ∀ j k, m j = m k → ∀ i ∈ T j, i ∈ T k → j=k) :
    Harbor.AllowedAt (avoid m T S) i (m j) := by
  constructor
  · intro u _ h k hk r hr
    by_cases he : r=i
    · subst r
      rw [change_self]
      exact fun hh => hj ((hd j k (Option.some.inj hh) _ hi hr).symm ▸ hk)
    rw [change_other he]
    exact h k hk r hr
  intro u hu f h k hk r hr
  by_cases he : r=i
  · rw [he,hu];simp
  have hh := h k hk r hr
  rwa [change_other he] at hh

omit [Fintype I] in
theorem combined (hf : Fine (1/2) (1+M.d) M.mesh L) (S : Finset I)
    (hc : ∀ j, (T j).card = H) (hr : ∀ j, (m j).2=true)
    (hd : ∀ j k, m j = m k → ∀ i ∈ T j, i ∈ T k → j=k) :
    event M.weight (avoid m T S) ≤ M.norm * Real.exp (-(S.card*(H*M.mesh/8))) := by
  induction S using Finset.induction_on with
  | empty => simpa [avoid,event] using M.total
  | @insert j S hj ih =>
    have he : avoid m T (insert j S) = fun u => avoid m T S u ∧ Harbor.emptyAt (m j) (T j) u :=
      funext fun u => by simp [avoid,and_comm]
    rw [he]
    have h := Harbor.empty_bound (by norm_num : (0:ℝ)<1/2)
      (by linarith [M.scene.hd] : 2*(1/2:ℝ)<1+M.d)
      (Frost.dtpos M.scene.hb N) hf (fun i hi => allowed (j:=j) hi hj hd)
    rw [hc,Crown.rate,hr,ite_eq_left rfl] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
    rw [card_insert_of_notMem hj,mul_left_comm,← Real.exp_add]
    push_cast
    unfold Board.mesh
    congr 2
    ring

end XY.Square.Spar
