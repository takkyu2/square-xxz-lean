module

public import XXZ.KiteDeviation

/-!
# From uniform failure to an absolute drift test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {h : Split p q} {v : Film L N} {j : q.Blocks}

theorem scale_count (h : Split p q) : Fintype.card p.Blocks = 8*Fintype.card q.Blocks := by
  rw [← Fintype.card_congr (Reef.chart h),Fintype.card_prod,Reef.bit_count,mul_comm]

theorem tilt (hp : Sleet.Fits p n B) (h : Split p q)
    (hh : ∀ i, q.hit (fails (octant h) a) i v) :
    a/128 ≤ uniform (fun b => spread (swing p n B b v)) := by
  have hn (b) : ∑ j, |swing p n B b v (h.down j 0)| ≤ ∑ i, |swing p n B b v i| := by
    rw [Reef.children h]
    exact single_le_sum (f:=fun c => ∑ j, |swing p n B b v (h.down j c)|)
      (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ 0)
  have he := sum_le_sum (s:=univ) fun j _ => detected hp h (hh j)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum_comm] at he
  simp only [spread,uniform,← Finset.sum_div,scale_count h,Reef.bit_count,Nat.cast_mul,Nat.cast_ofNat]
  have hz : 0 < (Fintype.card q.Blocks:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [he,sum_le_sum (s:=univ) fun b _ => hn b]

end XY.Square.Kite
