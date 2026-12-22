module

public import XXZ.CrewCut

/-!
# One step of the lower weight estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

def gain (M : Board L N) (D : ℕ) (a : Ticket L N) :=
  M.mesh*Crown.rate (1/2) (1+M.d) a.1/2*(D/2:ℝ)

theorem gain_nn (M : Board L N) (D : ℕ) (a : Ticket L N) : 0 ≤ gain M D a := by
  have hv : 0 < M.mesh := Frost.dtpos M.scene.hb N
  have he := rate_pos (by norm_num : (0:ℝ)<1/2)
    (by linarith [M.scene.hd] : 2*(1/2:ℝ)<1+M.d) a.1
  unfold gain; positivity

theorem increase (M : Board L N) (ha : a ∉ J) (hf : fresh u (insert a J))
    (hh : apart (insert a J))
    (hi : ∀ v, Fill u J v → (D/2:ℝ) ≤ (idle v a).card) :
    gain M D a * event M.weight (Fill u J) ≤ event M.weight (Fill u (insert a J)) := by
  have hd : 0 < M.mesh := Frost.dtpos M.scene.hb N
  have ht : 0 < (1/2:ℝ) := by norm_num
  have hk : 2*(1/2:ℝ) < 1+M.d := by linarith [M.scene.hd]
  have hv := rate_pos ht hk a.1
  rw [gain,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (places _ M.hw hi) (by positivity)).trans ?_
  rw [← full (a:=a) M.weight (mem_insert_self ..),Finset.mul_sum]
  exact sum_le_sum fun i h =>
    Harbor.down ht hk hd (fun v hv (he : Fill u J v) => he.more ha hf hh h hv)

end XY.Square.Crew
