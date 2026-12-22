module

public import XXZ.BandsAdditive

/-!
# The exact summed bill for a square dyadic annulus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

theorem count_shell (s : ℕ) : (shell s).card = 3*s^2 := by
  have h : s ≤ 2*s := by omega
  have hs : stack s ⊆ stack (2*s) := product_subset_product (range_mono h) (range_mono h)
  rw [shell,card_sdiff_of_subset hs,stack,stack,card_product,card_product,card_range,card_range]
  rw [Nat.sub_eq_of_eq_add (by ring : 2*s*(2*s)=3*s^2+s*s)]

theorem paid.collect {P : Program} {s : ℕ} {v : Note} (hp : paid P n s v) :
    ∃ (T : Chart) (Q : Box → Bill),
      Size T (3*(s:ℤ)^2*2^417) ∧ v.1 = foldPrice T ∧ Covers P (2^n) s Q ∧
      ∀ M r, tariff (2^n) s Q M r =
        (value T v.2 M r + 3*(s:ℝ)^2*rounding) / ((2^n:ℕ):ℝ)^2 := by
  obtain ⟨g,hg,rfl⟩ := hp
  unfold Recorded at hg
  choose! f h h₁ h₂ using hg
  refine ⟨combine (shell s) (fun z => f (orient z)),fun z => portfolio (f z) (g z).2,
    ?_,?_,fun z hz => h₂ _ hz,?_⟩
  · have hv := combine_size (shell s) (fun z => f (orient z)) (fun z hz => h _ (oriented hz))
    simpa only [count_shell,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hv
  · rw [Prod.fst_sum]
    exact (sum_congr rfl (fun z hz => h₁ _ (oriented hz))).trans
      (fold_sum (shell s) (fun z => f (orient z))).symm
  · intro M r
    rw [tariff,Prod.snd_sum,value_sum (shell s) _ (fun z => (g (orient z)).2)]
    simp only [portfolio,value,sum_add_distrib,sum_const,nsmul_eq_mul,count_shell,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]

end XY.Square.Bands.Ledger
