module

public import XXZ.CutChance

/-!
# Simultaneous toll certificates for an entire square of dual faces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Whirl

open Finset XY.Square.Tile SwapTail Cut

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}
  {a b d : ℝ}

def hub (k : ℕ) := Ico (len k) (2*len k)

theorem hub_size (k : ℕ) : (hub k).card = len k := by
  rw [hub,Nat.card_Ico]; omega

def AllClear (P : Point → Prop) (k : ℕ) :=
  ∀ i ∈ hub k ×ˢ hub k, Clear P k i

theorem hub_total (k : ℕ) : len k * len k * 2^Cut.bits k ≤ 2^(10000*2^k) := by
  have h₁ : len k ≤ 2^(5000*2^k) := by
    apply le_trans _ (total_count k)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ := (Nat.mul_le_mul_right (2^Cut.bits k) (Nat.le_succ _)).trans (total_count k)
  rw [mul_assoc,show 10000*2^k=5000*2^k+5000*2^k by omega,pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem clear_all (H : Plan ψ δ U V n fan k r c) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hn : 10001 ≤ (8*δ)^2/24*n) :
    Sure ψ (1/2) (fun σ => AllClear (passable ψ δ U V σ) k) := by
  let b := Real.exp (-((8*δ)^2/24)*↑(n*2^k:ℕ))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hs (i : Point) : Sure ψ (↑(2^Cut.bits k:ℕ)*b)
      (fun σ => Clear (passable ψ δ U V σ) k i) := by
    have ha := Sure.bunch (cert k i)
      (fun S σ => ∃ x ∈ S, passable ψ δ U V σ x)
      (fun _ hS => one_cert H ht hk hh hg hd hS)
    exact ha.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cert_count ..)) hb)
      (fun _ ha => ha)
  have hu := Sure.bunch (hub k ×ˢ hub k) (fun i σ => Clear (passable ψ δ U V σ) k i)
    (fun i _ => hs i)
  apply hu.mono _ (fun _ h => h)
  rw [card_product,hub_size,← mul_assoc,← Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hub_total k)) hb).trans
  have hh' : (↑(10000*2^k+1:ℕ):ℝ) ≤ (8*δ)^2/24*↑(n*2^k:ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2^k),
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have hx := exponential hh'
  rw [pow_succ] at hx
  unfold b
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul]
  push_cast at *
  exact hx

end XY.Square.Whirl
