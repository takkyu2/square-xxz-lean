module

public import XXZ.PrismBond

/-!
# Checking a finite support for products of two Pauli strings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

def marks : List ℕ → ℕ
  | [] => 0
  | i::v => Nat.lor (Nat.shiftLeft 1 i) (marks v)

theorem marks_bit (s : List ℕ) (i) : (marks s).testBit i = true ↔ i ∈ s := by
  induction s with
  | nil => simp [marks]
  | cons j s ih =>
    change (((1:ℕ) <<< j) ||| marks s).testBit i = true ↔ _
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_or]
    rw [Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=j)]

def contains (s : List ℕ) (x : ℕ) := Nat.beq (Nat.land (marks s) x) x

def holds (s : List ℕ) (u : Mask) := contains s u.1 && contains s u.2

theorem member_bit {i : Mark} {a : Dye} (hi : i ∈ slots a x n) :
    x.testBit i.1 = true := by
  induction n with
  | zero => simp [slots] at hi
  | succ n ih =>
    rw [slots,cond_eq_ite] at hi
    split at hi
    · rcases List.mem_cons.mp hi with rfl|hi
      · assumption
      exact ih hi
    exact ih hi

theorem member_at {s : List ℕ} {a : Dye} (hx : contains s x) (p : ℕ → Cell)
    {k : Cell × Dye} (hk : k ∈ place p (slots a x n)) : k.1 ∈ s.map p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  refine List.mem_map.mpr ⟨i.1,(marks_bit s _).mp ?_,rfl⟩
  have he : marks s &&& x = x := Nat.beq_eq.mp hx
  have hs := congrArg (fun b => Nat.testBit b i.1) he
  simpa only [Nat.testBit_and,member_bit hi,Bool.and_true] using hs

theorem out_string {s : List ℕ} {a : Dye} {u : Mask} (hu : holds s u)
    (hr : ∀ x ∈ s.map p, i ≠ point w x) :
    Commute (Dots.spin i a) (string w p u) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hu
  exact (out_run a _ (fun _ h => hr _ (member_at h₁ p h))).mul_right
    (out_run a _ (fun _ h => hr _ (member_at h₂ p h)))

def partialOp (w : World) (d : ℝ) (A : Op (Site w.L)) (e : Site w.L × Bool) :=
  (2:ℂ)⁻¹ • adOp (indexed w.L (aniso d) e) A

theorem gen_sum (w : World) (d : ℝ) (A : Op (Site w.L)) :
    gen w d A = ∑ e, partialOp w d A e := by
  have h : (w.t:ℂ) ≠ 0 := by exact_mod_cast w.ht.ne'
  rw [gen,H,box_eq,sum_ad,Finset.smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [partialOp,indexed,indexed,uniform_bond w.hl,smul_ad,sub_ad,smul_ad,
    show adOp 1 A = 0 by simp [adOp],smul_zero,sub_zero,smul_smul,div_eq_mul_inv,
    ← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem support_gen {u : Mask} {s : List ℕ} {l : List Dots.Edge}
    (hu : holds s u) (hn : l.Nodup) (hc : covers (s.map p) l) :
    ∀ᶠ w in large, ∀ d, gen w d (string w p u) =
      Dots.total l (fun e => partialOp w d (string w p u) (sendEdge w e)) := by
  filter_upwards [sends hn] with w hw d
  rw [gen_sum,← total_map,Dots.total,← List.sum_toFinset _ hw]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ hn'
  have hd := missing hc (mt List.mem_toFinset.mpr hn')
  have hi (a) := (out_string (w:=w) (a:=a) hu (fun x hx => (hd x hx).1)).mul_left
    (out_string (a:=a) hu (fun x hx => (hd x hx).2))
  have hh : Commute (indexed w.L (aniso d) e) (string w p u) :=
    (((hi .x).add_left (hi .y)).add_left (hi .z)).add_left ((hi .z).smul_left _)
  rw [partialOp,adOp,hh.eq,sub_self,smul_zero]

end XY.Square.Dots.Prism
