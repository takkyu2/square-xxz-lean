module

public import XXZ.LoomBond

/-!
# Environments between different column patterns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

def either (x y z : Rows) : List ℤ :=
  if z.isEmpty then List.replicate 19 0 else transfer 19 x y z

def sized (x : Rows) := x ≠ [] → x.length = 19

theorem either_ok (hx : sized x) (hy : y.length = 19) (hz : sized z) :
    Encodes 144 (either x y z) (link 19 x * block 19 50 y * link 19 z) ∧
    ∀ i j, |(link 19 x * block 19 50 y * link 19 z) i j| ≤ (offset 128:ℤ) := by
  by_cases he : z = []
  · simp only [either,he,List.isEmpty_nil,↓reduceIte,link,mul_zero]
    exact ⟨Encodes.zero ..,fun _ _ => by simp⟩
  rw [either,ite_eq_right (show ¬z.isEmpty by simpa)]
  by_cases hh : x = []
  · simp only [transfer,hh,List.isEmpty_nil,↓reduceIte,link,zero_mul]
    exact ⟨Encodes.zero ..,fun _ _ => by simp⟩
  have ht := mult_ok (by decide : space 32 50 88) (by decide : 19 ≤ 32) (hx hh) hy
  have hv := mult_ok (by decide : space 88 32 128) (by decide) ht.1 (hz he)
  simp only [transfer,ite_eq_right (show ¬x.isEmpty by simpa),link,ite_eq_right hh,
    ite_eq_right he,← ht.2,← hv.2]
  exact ⟨Encodes.extend (by decide : 0 < 128) (by decide : 128 ≤ 144) (d:=5)
    (by decide : 19 ≤ 2^5) hv.1,matrix_bound (by decide : 0 < 128) _⟩

namespace Board
variable (p : Board)

def between (x y : ℕ) := finish 144 19 (combine 19 89 fun j =>
  either (p.jump x j) (p.left j) (p.jump j y))

def support (x y : ℕ) : ZM 19 := ∑ j : Site, p.M x j * p.L j * p.M j y

variable (h : ∀ j : Site, p.Suitable j)

include h

theorem sized_jump (i j : Site) : sized (p.jump i j) := by
  intro hx
  have he := (p.agrees (h i).flip j).2
  simp [matching,hx] at he
  exact he.1

theorem between_ok (x y : Site) :
    block 19 144 (p.between x y) = p.support x y := by
  have hj (j : Site) := either_ok (p.sized_jump h x j) (p.agrees (h x).flip j).1
    (p.sized_jump h j y)
  have ht := combine_ok (b:=144) (n:=89) (r:=19)
    (fun j => either (p.jump x j) (p.left j) (p.jump j y))
    (fun j => p.M x j * p.L j * p.M j y) (fun j h => (hj ⟨j,h⟩).1)
  apply ht.finish (by decide)
  intro a b
  rw [Matrix.sum_apply]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt
    (sum_le_sum (fun j _ => (hj j).2 a b)) ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

theorem support_turn (x y : Site) : (p.support x y)ᵀ = p.support y x := by
  simp only [support,transpose_sum,transpose_mul,p.swap_ok (h _),p.left_symm (h _),
    Matrix.mul_assoc]

theorem env_eq (x y : Site) : env (p.bundle h) x y =
    ((2:ℝ)^115)⁻¹ • liftInt (p.support x y) := by
  rw [env,support,lift_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [arm,p.value_L h,liftInt_mul,liftInt_mul]
  simp only [bundle,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  norm_num

end Board

end XY.Square.Weld.Loom
