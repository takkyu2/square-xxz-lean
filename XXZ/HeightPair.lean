module

public import XXZ.DeletionPublic
public import XXZ.SwapProxy

/-!
# Weighted signed ladder pairs for comparing two insertion amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {x y i j : Y} {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

def link (x : Y) (i : Bool) (a : ℝ) := (a:ℂ) • ladder x i

theorem fixed_link (x : Y) (i : Bool) (a : ℝ) : Fixed (link x i a) :=
  (fixed_ladder x i).smul (Complex.conj_ofReal a)

theorem link_pos (x : Y) (i : Bool) (ha : 0 ≤ a) : Tower.Positive (link x i a) := by
  intro v hv
  rw [link,smul_mulVec]
  exact smul_nonneg (Complex.nonneg_iff.mpr ⟨ha, rfl⟩ : (0:ℂ) ≤ ↑a) (single_pos x i _ hv)

theorem link_line (x : Y) (i : Bool) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Upper.Line 1 (pulse ((↑(if i then -b else b):ℂ) • link x i a)) := by
  rw [link,smul_smul,← Complex.ofReal_mul]
  cases i
  · exact ladder_line x false (mul_nonneg hb ha)
  simpa only [ite_true,signed,neg_mul,Complex.ofReal_neg,neg_smul,smul_neg] using!
    ladder_line x true (mul_nonneg hb ha)

theorem pair (h : Jet M n A B V) (hw : Upper.Line 1 (pulse ((s:ℂ) • W)))
    (ht : Upper.Line 1 (pulse ((s:ℂ) • T))) (fw : Fixed W) (ft : Fixed T) :
    ∃ P, Jet P (n+2) ((s:ℂ) • (W+T)+A)
      ((s:ℂ)^2 • (W*T)+(s:ℂ) • ((W+T)*A)+B)
      ((s:ℂ)^2 • (W*T*V)) := by
  have hh := (h.step ht (ft.smul (Complex.conj_ofReal s))).step hw (fw.smul (Complex.conj_ofReal s))
  refine ⟨fun z => pulse ((s:ℂ) • W) z * (pulse ((s:ℂ) • T) z * M z),?_⟩
  convert hh using 1
  · module
  · simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_add,add_mul]
    module
  · simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq,mul_assoc]

theorem four (x y i j : Y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let P := link x true α; let Q := link y true β; let R := link i false γ; let S := link j false δ;
    ∃ F, Jet F (2+2) ((-a:ℂ) • (P+Q)+(b:ℂ) • (R+S))
      ((a:ℂ)^2 • (P*Q)-((a:ℂ)*b) • ((P+Q)*(R+S))+(b:ℂ)^2 • (R*S))
      (((a:ℂ)^2*(b:ℂ)^2) • (P*Q*(R*S))) := by
  obtain ⟨M,hM⟩ := pair (Jet.one Y) (s:=b) (link_line i false hγ hb) (link_line j false hδ hb)
    (fixed_link ..) (fixed_link ..)
  obtain ⟨F,hF⟩ := pair hM (s:=-a) (link_line x true hα ha) (link_line y true hβ ha)
    (fixed_link ..) (fixed_link ..)
  simp only [Complex.ofReal_neg,add_zero,mul_zero,smul_zero,mul_one,Matrix.mul_smul,
    smul_smul,neg_sq,neg_mul,neg_smul,← sub_eq_add_neg] at hF
  dsimp only
  rw [neg_smul]
  exact ⟨F,hF⟩

end XY.Square.Height
