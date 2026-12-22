module

public import XXZ.BandsCubic

/-!
# The inverse upper bound as a finite harmonic linear form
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

abbrev Harmonics := Cell → ℝ

def notes (x y : ℝ) : Harmonics := fun z => basis z x y

def second (h : Harmonics) := (h (0,0)+h (2,0)+2*h (1,1))/4
def third (h : Harmonics) := (9*h (1,0)+h (3,0)+6*h (2,1))/16

def Cubic.charge (p : Cubic) : Ticket where
  toFun h := p.c₀*h (0,0)+p.c₁*h (1,0)+p.c₂*second h+p.c₃*third h
  map_add' f g := by simp only [second,third,Pi.add_apply]; ring
  map_smul' a f := by
    simp only [second,third,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem Cubic.continuous (p : Cubic) : Continuous p.charge := by
  simp only [charge,LinearMap.coe_mk,AddHom.coe_mk,second,third]
  fun_prop

theorem Cubic.price (p : Cubic) (x y : ℝ) :
    p.charge (notes x y) = p.atGap (1-dispersion x y) := by
  have he (z : ℝ) : harm 2 z = 2 * cos (π*z)^2 - 1 := by
    rw [harm,Int.cast_ofNat,mul_comm _ (2:ℝ),cos_two_mul]
  have hf (z : ℝ) : harm 3 z = 4 * cos (π*z)^3 - 3 * cos (π*z) := by
    rw [harm,Int.cast_ofNat,mul_comm _ (3:ℝ),cos_three_mul]
  simp only [charge,LinearMap.coe_mk,AddHom.coe_mk,second,third,notes,basis,he,hf,
    atGap,dispersion]
  norm_num [harm]
  ring

theorem stretch_mem (hi : I < m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    stretch m I x ∈ Set.Icc (0:ℝ) 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hx' := hx.1
  have hi' : (I:ℝ)+1 ≤ m := by exact_mod_cast hi
  rw [stretch,Set.mem_Icc,div_le_iff₀ hm]
  exact ⟨by positivity,by linarith only [hi',hx.2]⟩

theorem cut_bounds (hi : I < m) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hu : cos (π*stretch m I 0) ≤ b) (hl : a ≤ cos (π*stretch m I 1)) :
    cos (π*stretch m I x) ∈ Set.Icc a b := by
  have he {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hst : s ≤ t) :
      cos (π*stretch m I t) ≤ cos (π*stretch m I s) := by
    apply cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg pi_pos.le (stretch_mem hi hs).1
    · exact mul_le_of_le_one_right pi_pos.le (stretch_mem hi ht).2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add_right hst _) (by positivity)) pi_pos.le
  exact ⟨hl.trans (he hx (by simp) hx.2),(he (by simp) hx hx.1).trans hu⟩

end XY.Square.Bands
