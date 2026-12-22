module

public import XXZ.SourcesPrice

/-!
# Supporting planes for normalized prices without a differentiability hypothesis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

def offer (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y Z D : κ → ℝ) :=
  (mean p s P X Y (profile P Z D 1)).re

theorem offer_eq (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y Z D : κ → ℝ) :
    offer p s P X Y Z D = ∑ i,
      (Z i * (2*(moment p s P X Y (P i) false).re) +
       D i * (-2*(moment p s P X Y (P i) false).im)) := by
  simp only [offer,profile,map_sum,Complex.re_sum,localField,mul_one,map_add,map_smul,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,pauliX,W,map_sub,Complex.I_mul_re,Complex.sub_im]
  refine sum_congr rfl fun i _ => ?_
  change Z i * (_ + (moment p s P X Y (P i) true).re) +
    D i * (-(_ - (moment p s P X Y (P i) true).im)) = _
  rw [moment_adj,Complex.conj_re,Complex.conj_im]
  unfold moment
  ring

theorem score_le (p : Parameters) (hs : 0 < s) (P : κ → Site L) (X Y Z D : κ → ℝ) :
    score p s P X Y + offer p s P X Y Z D - offer p s P X Y X Y ≤ score p s P Z D := by
  let m := mean p s P X Y
  have he : (m (generator p s P X Y)).re = Pin.peak (generator p s P X Y) := cold_val _
  have hh : (m (generator p s P Z D)).re ≤ Pin.peak (generator p s P Z D) := cold_peak _ (gen_herm ..)
  have eq (X Y : κ → ℝ) : (m (generator p s P X Y)).re =
      (m (Pin.gen p L)).re + s*(s*(m (background L)).re + (m (profile P X Y 1)).re) := by
    simp only [generator,drive,map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
  rw [eq] at he hh
  rw [score,score,le_div_iff₀ hs,sub_mul,add_mul,div_mul_cancel₀ _ hs.ne']
  unfold offer
  unfold m at he hh
  linarith only [he,hh]

def fee (d : Regime U p) (J : Marks d κ) (X Y Z D : κ → ℝ) :=
  ∑ i, (Z i * longitudinal d J X Y i + D i * transverse d J X Y i)

theorem fee_limit (d : Regime U p) (J : Marks d κ) (X Y Z D : κ → ℝ) :
    Tendsto (fun i => offer (d.road.z i) (d.s i) (J i) X Y Z D / magnetization p)
      U (𝓝 (fee d J X Y Z D)) := by
  simp only [fee,longitudinal,transverse,realPart,transPart,offer_eq,Finset.sum_div,add_div,mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hh := value_limit d J X Y (fun a => J a i) false
  exact ((((Complex.continuous_re.continuousAt.tendsto.comp hh).div_const
    (magnetization p)).const_mul 2).const_mul (Z i)).add
      ((((Complex.continuous_im.continuousAt.tendsto.comp hh).div_const
        (magnetization p)).const_mul (-2)).const_mul (D i))

theorem support (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p) (X Y Z D : κ → ℝ) :
    price d J X Y + fee d J X Y Z D - fee d J X Y X Y ≤ price d J Z D := by
  refine le_of_tendsto_of_tendsto (((price_limit d J X Y).add (fee_limit d J X Y Z D)).sub
    (fee_limit d J X Y X Y)) (price_limit d J Z D) ?_
  filter_upwards [d.pos] with i hi
  rw [← add_div,← sub_div]
  exact div_le_div_of_nonneg_right (score_le _ hi _ _ _ _ _) hm.le

theorem price_zero (d : Regime U p) (J : Marks d κ) : price d J 0 0 = 0 := by
  have h : |limUnder (U : Filter ι) (billAt d J 0 0)| ≤ 0 := by
    have hh := d.zero.mul_const 2
    rw [zero_mul] at hh
    refine le_of_tendsto_of_tendsto (bill_limit d J 0 0).abs hh ?_
    filter_upwards [d.road.zone,d.pos] with i hz hi
    simpa [billAt,allowance] using score_bound hz hi (J i) 0 0
  rw [price,abs_nonpos_iff.mp h,zero_div]

theorem price_upper (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (X Y : κ → ℝ) : price d J X Y ≤ fee d J X Y X Y := by
  have hh := support d J hm X Y 0 0
  rwa [price_zero,show fee d J X Y 0 0 = 0 by simp [fee],add_zero,sub_nonpos] at hh

end XY.Square.Sources
