module

public import XXZ.WickSmall

/-!
# The filling satisfies the full strand correspondence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
variable {r l : ℕ}
variable {φ ψ : Film L N} {i₀ : ℕ}
include pack

theorem reserve (hz : z=B^16*B) : 2/(z:ℝ) ≤ M.e := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (le_trans (by decide : 1 ≤ 64) pack.size.wide)
  have hd : (B:ℝ)^2 ≤ z := by
    rw [hz,Nat.cast_mul,Nat.cast_pow,← pow_succ]
    exact pow_le_pow_right₀ hb (by decide)
  have hb' : 0 < (B:ℝ) := by linarith
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) hd).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  exact le_trans (by norm_num : (2:ℝ) ≤ 3) pack.size.reserve.le

include hf in
theorem trace (t : Tower n p M.p) (hz : z=B^16*B) :
    Cord.Trace M u v (relation B h A w u v) where
  out := (pack.patch hf).out
  back := (pack.patch hf).back
  find := pack.find hf t
  zero := fun x => Knot.fixed (pack.initial x)
  fixed := fun _ _ he => ⟨Knot.fixed (pack.original he (.inl rfl)),
    Knot.fixed (pack.original he (.inr rfl))⟩
  keep := fun _ _ he => hf.keeps _ _ he
  small := carry (P:=fun a => ¬relation B h A w u v a a) t
    (fun k => (pack.fraction k).trans (pack.reserve hz))

end Batch

end XY.Square.Spool
