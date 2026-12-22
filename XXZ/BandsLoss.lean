module

public import XXZ.BandsRounded

/-!
# Charging all signed odd Fourier coefficients for the quadrature error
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

def Close (h h' : Harmonics) :=
  ∀ z, Boxed 5 z → |h z-h' z| ≤ 5/10^21

theorem disc_card (n : ℕ) : (disc n).card ≤ (2*n+1)^2 := by
  let I := Finset.Icc (-(n:ℤ)) n
  have hI : I.card = 2*n+1 := by unfold I; rw [Int.card_Icc]; omega
  have hs : disc n ⊆ I ×ˢ I := filter_subset _ _
  exact (card_le_card hs).trans_eq (by rw [card_product,hI,sq])

theorem oddRow_price {h h' : Harmonics} (he : Close h h') (hm : Eligible M)
    {a b : ℕ} (hs : a+b ≤ 5) (p : ℝ) :
    p * oddRow M (a+b) h ≤ p * oddRow M (a+b) h' +
      |p| * (2*((a:ℝ)+b)+1)^2 * (5/10^21 * (cost a * cost b)) := by
  have hh : |oddRow M (a+b) h - oddRow M (a+b) h'| ≤
      (2*((a:ℝ)+b)+1)^2 * (5/10^21 * (cost a * cost b)) := by
    simp only [oddRow,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,← sub_mul]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ disc (a+b), 5/10^21 * (cost a * cost b) := by
        refine sum_le_sum fun z hz => ?_
        have hx : Boxed 5 z := by
          have hu := mem_disc.mp hz
          unfold SwapTail.count at hu
          exact ⟨by omega,by omega⟩
        rw [abs_mul]
        exact mul_le_mul (he z hx) (hm z a b) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by unfold cost; positivity)
        exact_mod_cast disc_card (a+b)
  rw [← sub_le_iff_le_add',← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc |p|]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

def Rates.loss (p : Rates) :=
  (18*|p.first| + 12544*|p.third| + 11894784*|p.fifth|) * (5/10^21)

theorem Rates.safe {h h' : Harmonics} (he : Close h h') (hm : Eligible M)
    (p : Rates) (hp : 0 ≤ p.inv) (hr : 0 ≤ r) (hd : a ≤ b) :
    p.net h a M r ≤ p.net h' b M r + p.loss := by
  have hh := oddRow_price he hm (a:=0) (b:=1) (by decide) p.first
  have hu := oddRow_price he hm (a:=1) (b:=2) (by decide) p.third
  have hv := oddRow_price he hm (a:=2) (b:=3) (by decide) p.fifth
  norm_num [cost,Nat.factorial] at hh hu hv
  unfold net loss
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left hd (mul_nonneg hp hr)]

end XY.Square.Bands
