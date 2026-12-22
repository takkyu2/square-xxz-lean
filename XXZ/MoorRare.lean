module

public import XXZ.MoorPrice

/-!
# Separated record times with polynomially many bands
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

def clear [NeZero z] (h : p.t.width=z*H) (j : p.Blocks) (u : Story L N) :=
  ¬ (alarm p (ends h) 1 j u ∨ alarm p (Gale.pair h) 2 j u)

set_option maxHeartbeats 600000 in
theorem rare [NeZero B] (hp : Sleet.Fits p M.n B)
    (ht : p.t.width=B^16*B*H) (hc : (B:ℝ)^16*H*M.mesh=1) (hb : 64 ≤ B)
    (hd : M.d ≤ 1) (ha : 0 ≤ a) (he : 729*(2*a+4)+1 ≤ 7*Real.log B) :
    Rare M.weight M.norm a (fun j u => ¬clear ht j u) := by
  have hw : Gale.law (1/2) (1+M.d) M.mesh L N M.norm := M.total
  have hx : 0 < (1/2:ℝ) := by norm_num
  have hk : 2*(1/2:ℝ) < 1+M.d := by linarith [M.scene.hd]
  have hδ : 0 < M.mesh := Frost.dtpos M.scene.hb N
  have hh : 0 ≤ 2*a+4 := by linarith
  have hL := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega))
  have hs : 0 ≤ 12*Real.log B := by linarith
  have hu (j : p.Blocks) (w k : Fin (B^16*B)) :=
    price hp hb hx hk (by linarith) hδ hc j _ (twins_size ht j w k)
  have h₁ := alarms hw hx hk hδ hs hh (ends ht) (fun j _ => hu j _ _) (y:=1) (by simp;linarith)
  have h₂ := alarms hw hx hk hδ hs hh (Gale.pair ht) (fun j _ => hu j _ _) (y:=2) (by
    rw [Fintype.card_fin,← pow_succ,Nat.cast_pow,Real.log_pow]
    push_cast;linarith)
  exact (h₁.either h₂ M.hw M.hz hh).restrict M.hw M.hz
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (fun _ _ h => not_not.mp h)

end XY.Square.Moor
