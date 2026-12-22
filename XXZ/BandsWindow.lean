module

public import XXZ.BandsAssemble

/-!
# Quartic Bernstein partitions and the seven simultaneous upper filters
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

abbrev Tap := Fin 5
abbrev Pin := Tap × Tap

def quart (i : Tap) (x : ℝ) :=
  (Nat.choose 4 i : ℝ) * x ^ (i:ℕ) * (1-x) ^ (4-(i:ℕ))

def weight (p : Pin) (x y : ℝ) := quart p.1 x * quart p.2 y

theorem quart_pos (h : x ∈ Set.Icc (0:ℝ) 1) (i : Tap) : 0 ≤ quart i x := by
  have := h.1
  have := sub_nonneg.mpr h.2
  unfold quart
  positivity

theorem quart_total (x : ℝ) : ∑ i, quart i x = 1 := by
  norm_num [Fin.sum_univ_succ,quart,Tap,Nat.choose]
  ring

theorem weight_pos (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (p : Pin) : 0 ≤ weight p x y :=
  mul_nonneg (quart_pos hx _) (quart_pos hy _)

theorem weight_total (x y : ℝ) : ∑ p, weight p x y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← mul_sum,quart_total,mul_one]

def stretch (m I : ℕ) (x : ℝ) := (I+x)/m

def Above (P : Program) (m I J : ℕ) (A : Pin → Values) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ k,
    screen P (stretch m I x) (stretch m J y) k ≤ ∑ p, weight p x y * A p k

def Admissible (P : Program) (m I J : ℕ) (B : Pin → Rates) :=
  ∃ A, Above P m I J A ∧ ∀ p, Majorizes (B p) (A p)

theorem Admissible.price {B : Pin → Rates}
    (hb : Admissible P m I J B) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : Sound M r (stretch m I x) (stretch m J y) w)
    (hd : 0 < max (stretch m I x) (stretch m J y)) :
    offPeak (screen P (stretch m I x) (stretch m J y)) (stretch m I x) (stretch m J y) w ≤
      ∑ p, weight p x y * (B p).price M r (stretch m I x) (stretch m J y) := by
  have hh : ¬(stretch m I x = 0 ∧ stretch m J y = 0) := by
    rintro ⟨e,f⟩
    simp [e,f] at hd
  obtain ⟨A,ha,hb⟩ := hb
  rw [offPeak_eq,ite_eq_right hh,sub_zero]
  refine (h.toControls.readout_le (v':=fun k => ∑ p, weight p x y * A p k) (ha x hx y hy)).trans ?_
  unfold readout
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.price (hb p) hd) (weight_pos hx hy p)

theorem Admissible.pos {B : Pin → Rates} (hb : Admissible P m I J B) (p : Pin) :
    0 ≤ (B p).inv := by
  obtain ⟨_,_,h⟩ := hb
  exact (h p).nonneg

end XY.Square.Bands
