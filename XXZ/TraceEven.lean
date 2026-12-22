module

public import XXZ.TraceQuery
public import XXZ.BandsRayPay
public import XXZ.BandsClosing

/-!
# Exact integer combination of spatial moments and the even filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum
open Ledger Factor

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Dots.Index} {l : List Term} {u v : ℕ} {C : Chart}

def profile (w : World) : Moments := fun n z => label n z w / (12*2^n)

theorem profile_sym (w : World) (n : ℕ) (z : Cell) : profile w n (rep z) = profile w n z := by
  rw [profile,profile,label_sym]

theorem label_eq (w : World) (hi : w.Iso) (n : ℕ) (z : Cell) :
    label n z w = 12 * mixedCost (w.at_iso hi) (1/3) z n / w.t^n := by
  have he := score_eq w hi (rep z) (n/2) ((n+1)/2)
  have hs : mixedCost (w.at_iso hi) (1/3) (rep z) n = mixedCost (w.at_iso hi) (1/3) z n :=
    (spatial_sym w.hl w.ht (w.at_iso hi) (power n) (1/3)).at_rep z
  rw [show n/2 + (n+1)/2 = n by omega,hs] at he
  rw [label,← he,mul_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ w.ht.ne')]

theorem profile_eq (w : World) (hi : w.Iso) (ht : w.t = 1/2) :
    profile w = moments (w.at_iso hi) (1/3) := by
  funext n z
  simp only [profile,label_eq w hi,moments,ht,div_pow,one_pow]
  field_simp

theorem Covers.unit (h : Covers D l) (hn : n ≤ 5) (z : Cell) (c : ℤ) :
    Comes D (purchase l n z (c * 2^(5-n))) (fun w => 384 * ((c:ℝ) * profile w n z)) := by
  filter_upwards [h.buy n z (c * 2^(5-n))] with w hw
  rw [profile]
  have he : (2:ℝ)^(5-n)*2^n = 32 := by rw [← pow_add,Nat.sub_add_cancel hn]; norm_num
  convert hw using 1
  push_cast
  field_simp
  linear_combination -12 * (c:ℝ) * label n z w * he

def evReport (l : List Term) (C : Chart) (k : ℕ) :=
  collect (fun (i : ℕ) => collect (fun (j : ℕ) => purchase l (2*k) (i,j)
    (C k i j * 2^(5-2*k))) (List.range 26)) (List.range 26)

def evenSum (C : Chart) (M : Moments) (k : ℕ) :=
  ∑ i ∈ range 26, ∑ j ∈ range 26, (C k i j:ℝ) * M (2*k) (i,j)

theorem total_range {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    Dots.total (List.range n) f = ∑ i ∈ range n, f i := by
  rw [Dots.total,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem Covers.even (h : Covers D l) (C : Chart) (k : ℕ) (hk : k ≤ 2) :
    Comes D (evReport l C k) (fun w => 384 * evenSum C (profile w) k) := by
  have he (w) : 384 * evenSum C (profile w) k =
      Dots.total (List.range 26) fun i => Dots.total (List.range 26) fun j =>
        384 * ((C k i j:ℝ) * profile w (2*k) (i,j)) := by
    simp only [total_range,evenSum,mul_sum]
  simp only [he]
  unfold evReport
  apply collect_ok (f:=fun w i => Dots.total (List.range 26) fun j =>
    384 * ((C k i j:ℝ) * profile w (2*k) (i,j)))
  intro i _
  apply collect_ok (f:=fun w j => 384 * ((C k i j:ℝ) * profile w (2*k) (i,j)))
  exact fun j _ => h.unit (by omega) _ _

def Quiet (C : Chart) := ∀ k : ℕ, 3 ≤ k → ∀ i j, C k i j = 0

theorem quiet (C : Chart) (u v : Ledger.Rows) : Quiet (Rays.base C u v) := by
  intro k hk i j
  simp only [Rays.base,ite_eq_right (show k ≠ 0 by omega),ite_eq_right (show k ≠ 1 by omega),
    ite_eq_right (show k ≠ 2 by omega)]

def evenPart (C : Chart) (M : Moments) :=
  evenSum C M 0 + evenSum C M 1 + evenSum C M 2

theorem even_total (hq : Quiet C) (hg : Ground t K (2*K) L ψ) (a : ℝ) :
    Bands.total (program C) hg a = evenPart C (moments hg a) / unitPrice := by
  have hv (k : Slot) (h : 3 ≤ k.val) : program C k (spatial hg a (channel k)) = 0 := by
    simp [program,hq k.val h]
  rw [Bands.total,Fin.sum_univ_seven,hv 3 (by decide),hv 4 (by decide),hv 5 (by decide),
    hv 6 (by decide),add_zero,add_zero,add_zero,add_zero,evenPart,add_div,add_div]
  rfl

end XY.Square.Bands.Spins
