module

public import XXZ.BandsPlate

/-!
# Fourier matching for arbitrary finite spectral tests, including the removed point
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
  {W : Screen} {F : Grid}

abbrev Ticket := (Cell → ℝ) →ₗ[ℝ] ℝ
abbrev Program := Slot → Ticket

def screen (P : Program) : Screen := fun x y k => P k (fun z => basis z x y)

def total (P : Program) (hg : Ground t K (2*K) L ψ) (a : ℝ) :=
  ∑ k, P k (spatial hg a (channel k))

def strength (P : Program) := screen P 0 0 0

theorem match_channel (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : ℝ) (P : Program) (k : Slot) :
    ∑ p : Site L, screen P (horizontal p) (vertical p) k * blended hg a p (channel k) =
      volume L * P k (spatial hg a (channel k)) := by
  have hh : ∑ p, (blended hg a p (channel k)) • harmonicAt p =
      volume L • spatial hg a (channel k) := by
    funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (harmonic_invert hl ht hg (channel_regular k) a z)
  have he := congrArg (P k) hh
  rw [map_sum,map_smul,smul_eq_mul] at he
  refine Eq.trans (sum_congr rfl fun p _ => ?_) he
  rw [map_smul,smul_eq_mul,mul_comm]
  simp only [screen,horizontal,vertical,basis_fold]
  rfl

theorem match_total (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : ℝ) (P : Program) (h : L+3 = 2*n) :
    area n (deposit L (off (screen P) (blended hg a))) =
      volume L * total P hg a - strength P * blended hg a 0 1 := by
  rw [area_sum h,off_sum,total,strength]
  unfold readout
  rw [sum_comm,mul_sum]
  simp only [match_channel hl ht hg]

def Eligible (M : Moments) :=
  ∀ z u v, |M (u+v) z| ≤ cost u * cost v

def here (N i : ℕ) := 2*N*(i+1)-3

theorem here_side (hN : 2 ≤ n) (i : ℕ) : here n i + 3 = 2*(n*(i+1)) := by
  unfold here
  rw [← mul_assoc]
  apply Nat.sub_add_cancel
  calc
    3 ≤ 2*n*1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_pos i)

theorem here_cofinal (hN : 2 ≤ n) : Tendsto (here n) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro i
  have he := here_side hN i
  have hu := Nat.mul_le_mul_right (i+1) hN
  change i ≤ here n i
  omega

theorem here_even (hN : 2 ≤ n) (i) : Even (here n i + 3) := by
  rw [here_side hN,two_mul]
  exact ⟨_,rfl⟩

end XY.Square.Bands
