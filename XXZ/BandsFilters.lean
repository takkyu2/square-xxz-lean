module

public import XXZ.BandsBlend
public import XXZ.BandsCharge

/-!
# Tensor-product controls for one harmonic and for the seven program slots
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def mixTable (m I J : ℕ) (x y : ℝ) : Harmonics :=
  ∑ p, weight p x y • panelCoeff m I J p

theorem blend_pair (m I J : ℕ) (x y : ℝ) (i j : ℤ) :
    blend m I i x * blend m J j y =
      ∑ p : Pin, weight p x y * (control m I p.1 i * control m J p.2 j) := by
  rw [Fintype.sum_prod_type]
  simp only [blend,casteljau,weight,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

theorem mixTable_error (m I J : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (z : Cell) :
    |notes (stretch m I x) (stretch m J y) z - mixTable m I J x y z| ≤ allowance m z := by
  have he : mixTable m I J x y z =
      weave (fun k => blend m I k x) (fun k => blend m J k y) z := by
    simp only [mixTable,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,panelCoeff,weave,blend_pair,
      mul_div_assoc',mul_add,← Finset.sum_div,sum_add_distrib]
  rw [he]
  exact woven_error z (fun i => harm_bounds i (stretch m I x)) (fun i => harm_bounds i (stretch m J y))
    (fun k => blend_error m I k hx) (fun k => blend_error m J k hy)

def Budgets (T : Ticket) (g : Harmonics) (b : ℝ) :=
  ∀ h : Harmonics, (∀ z, |h z| ≤ g z) → |T h| ≤ b

theorem Budgets.screen_le {g : Harmonics} (hh : Budgets (P k) g b) (hg : ∀ z, 1 ≤ g z)
    (x y : ℝ) : screen P x y k ≤ b :=
  (le_abs_self _).trans <| hh _ fun z => (basis_bound z x y).trans (hg z)

theorem filters {A : Pin → Values} {E : Values}
    (he : ∀ k, Budgets (P k) (allowance m) (E k))
    (ha : ∀ p k, P k (panelCoeff m I J p) + E k ≤ A p k) :
    Above P m I J A := by
  intro x hx y hy k
  have hh := (he k) (notes (stretch m I x) (stretch m J y) - mixTable m I J x y) (mixTable_error m I J hx hy)
  rw [map_sub,mixTable,map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  have hv := sum_le_sum (s:=univ) fun p _ => mul_le_mul_of_nonneg_left (ha p k) (weight_pos hx hy p)
  simp only [mul_add,sum_add_distrib,← sum_mul,weight_total,one_mul] at hv
  change P k (notes (stretch m I x) (stretch m J y)) ≤ _
  linarith only [le_abs_self _ |>.trans hh,hv]

end XY.Square.Bands
