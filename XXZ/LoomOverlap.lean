module

public import XXZ.LoomEnergy

/-!
# Closing a pair of packed arms across the two central sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

def diagSum (b : ℕ) (x : Rows) := addUp 19 fun i => val b x i i

theorem diagSum_eq (b : ℕ) (x : Rows) :
    diagSum b x = trace (block 19 b x) := by
  rw [diagSum,addUp_eq]
  rfl

def closeV (u v : Rows) := dot 19 (val 144 v) (val 144 (trans 19 144 u))

def bridge (u v y z : Rows) :=
  if y.isEmpty || z.isEmpty then (0 : ℤ) else
    diagSum 376 (mult 19 184 184 376 (mult 19 144 32 184 u y) (mult 19 144 32 184 v z))

set_option exponentiation.threshold 512 in
theorem bridge_eq (hx : x.length = 19) {v : Rows} (hv : v.length = 19)
    (hy : sized y) (hz : sized z) :
    bridge x v y z = trace ((block 19 144 x * link 19 y) *
      (block 19 144 v * link 19 z)) := by
  by_cases he : y = []
  · simp [bridge,he,link]
  by_cases hh : z = []
  · simp [bridge,hh,link]
  have ha := mult_ok (by decide : space 144 32 184) (by decide : 19 ≤ 32) hx (hy he)
  have hb := mult_ok (by decide : space 144 32 184) (by decide : 19 ≤ 32) hv (hz hh)
  have hc := mult_ok (by decide : space 184 184 376) (by decide) ha.1 hb.1
  simp only [bridge,ite_eq_right (show ¬(y.isEmpty || z.isEmpty) by simp [he,hh]),
    link,ite_eq_right he,ite_eq_right hh,diagSum_eq,hc.2,ha.2,hb.2]

namespace Board
variable (p : Board) (h : ∀ j : Site, p.Suitable j)

include h in
theorem valueV {i j : Site} {u v : Rows} (hu : p.checkArm j i u v) :
    closeV u v = p.priceV i j := by
  have ha := p.arm_ok h hu
  have hx : u.length = 19 := by
    rw [checkArm,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hu
    rw [← hu.1.2,between]
    have hdr (l : Site) := either_ok (p.sized_jump h j l)
      (p.agrees (h j).flip l).1 (p.sized_jump h l i)
    exact finish_length (combine_ok (b:=144) (n:=89) (r:=19)
      (fun l => either (p.jump j l) (p.left l) (p.jump l i))
      (fun l => p.M j l * p.L l * p.M l i) (fun l hl => (hdr ⟨l,hl⟩).1))
  rw [closeV,dot_ok (A:=block 19 144 v) (B:=block 19 144 (trans 19 144 u))
    (fun _ _ => rfl) (fun _ _ => rfl),ha.2.2,trans_value (by decide) (by decide) hx,
    ha.2.1,p.support_turn h]
  rfl

include h in
theorem valueH {i j a b : Site} {u v w x : Rows}
    (hl : p.checkArm a i u v) (hr : p.checkArm j b w x) :
    bridge v x (p.jump i j) (p.jump b a) = p.priceH i j a b := by
  have ha := p.arm_ok h hl
  have hb := p.arm_ok h hr
  rw [bridge_eq ha.1 hb.1 (p.sized_jump h i j) (p.sized_jump h b a),ha.2.2,hb.2.2]
  rfl

end Board

end XY.Square.Weld.Loom
