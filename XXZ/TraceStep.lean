module

public import XXZ.TraceKey
public import XXZ.TraceWave
public import XXZ.DotsPacked

/-!
# Certified local templates for the normalized commutator with a bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {p : ℕ → Cell}

def appendPair (x y : Dots.Product) : Dots.Product := (Nat.add x.1 y.1,x.2 ++ y.2)
def prodPoly (u v : Poly) : Poly := u.flatMap fun x => v.map (appendPair x)

theorem multiply (w p) (x y) :
    unitOp w p (appendPair x y) = unitOp w p x * unitOp w p y := by
  simp only [unitOp,appendPair,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Dots.place,List.map_append,
    run_append,Nat.add_eq,pow_add]
  rw [mul_comm]

theorem eval_prod (w p) (u v : Poly) :
    evaluate w p (prodPoly u v) = evaluate w p u * evaluate w p v := by
  induction u with
  | nil => simp [evaluate,prodPoly]
  | cons a u ih =>
    simp only [evaluate,prodPoly,List.flatMap_cons,total_append,total_map,multiply,
      total_cons,Matrix.add_mul,total_mul] at ih ⊢
    rw [ih]

def twoPoly := lines (0,[0,1]) .z

theorem eval_edge (w p) : evaluate w p twoPoly = link w (p 0) (p 1) := by
  rw [twoPoly,lines_part]
  have hh := draw_matching w [(p 0,p 1)]
  simp only [part,art,push,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    show Dots.twist 2 = 1 by simp [Dots.twist]]
  change (1:ℂ) • draw w (flat [(p 0,p 1)]) (fill [(p 0,p 1)].length (tops 0 .z)) = _
  rw [one_smul,hh]
  simp [Dots.chain]

def checkStep (B : Label) (v : Lin Label) (c : Dye) : Bool :=
  vanishes ((prodPoly twoPoly (lines B c),1)::(prodPoly (lines B c) twoPoly,-1)::
    v.map fun a => (lines a.1 c,(-2)*a.2))

theorem eval_rhs (w : World) (p) (v : Lin Label) (c : Dye) :
    lin (v.map fun a => (lines a.1 c,(-2)*a.2)) (evaluate w p) =
    (-2:ℂ) • lin v (fun a => part w (push p a) c) := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    simp only [lin,List.map_cons,total_cons,smul_add,smul_smul,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat,lines_part] at ih ⊢
    rw [ih]

def localStep (w : World) (x y : Cell) (A : Op (Site w.L)) :=
  (2:ℂ)⁻¹ • adOp (link w x y) A

theorem apply_step {B : Label} {v : Lin Label} {c : Dye} (h : checkStep B v c)
    (hp : Function.Injective p) :
    ∀ᶠ w in large, localStep w (p 0) (p 1) (part w (push p B) c) =
      lin v (fun a => part w (push p a) c) := by
  filter_upwards [zero_test h hp] with w hw
  unfold lin at hw
  rw [total_cons,total_cons,← lin,eval_rhs] at hw
  simp only [Int.cast_one,Int.cast_neg,one_smul,neg_one_smul,eval_prod,eval_edge,lines_part] at hw
  rw [← add_assoc,← sub_eq_add_neg,neg_smul,← sub_eq_add_neg,sub_eq_zero] at hw
  rw [localStep,adOp,hw,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

structure Stencil where
  size : ℕ
  input : Label
  output : Lin Label

def valid (s : Stencil) : Bool :=
  Nat.ble 2 s.size && short s.size s.input && s.output.all (fun a => short s.size a.1) &&
    [Dye.x,.y,.z].all (checkStep s.input s.output)

structure Step where
  s : Stencil
  ok : valid s

end XY.Square.Bands.Spins
