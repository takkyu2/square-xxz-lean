module

public import XXZ.BandsFares

/-!
# From the torus to four indexed grids with only the Bragg coefficient removed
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

abbrev Grid := Bool → Bool → ℕ → ℕ → ℝ
abbrev Screen := ℝ → ℝ → Values

def area (m : ℕ) (F : Grid) := ∑ c, ∑ d, ∑ i ∈ range m, ∑ j ∈ range m, F c d i j

def deposit (L : ℕ) (f : Site L → ℝ) : Grid :=
  fun c d i j => f (unit L c i,unit L d j)

theorem area_sum (h : L+3 = 2*n) (f : Site L → ℝ) :
    area n (deposit L f) = ∑ p, f p := by
  symm
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (order h)]
  simp only [Fintype.sum_prod_type,area,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro c _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (order h)]
  simp only [Fintype.sum_prod_type]
  rfl

def OnGrid (n : ℕ) (W : Screen) (M : Moments) (r : ℝ) (F : Grid) :=
  ∀ c d i j, i < n → j < n →
    ∃ w, Sound M r (point n c i) (point n d j) w ∧
      F c d i j = offPeak (W (point n c i) (point n d j)) (point n c i) (point n d j) w

def off (W : Screen) (P : Site L → Law) (p : Site L) :=
  offPeak (W (horizontal p) (vertical p)) (horizontal p) (vertical p) (P p)

theorem to_grid (h : L+3 = 2*n) (W : Screen) (P : Site L → Law)
    (hp : ∀ p, Sound M r (horizontal p) (vertical p) (P p)) :
    OnGrid n W M r (deposit L (off W P)) := by
  intro c d i j hi hj
  refine ⟨P (unit L c i,unit L d j),?_,?_⟩
  · simpa only [horizontal,vertical,fraction_unit h c hi,fraction_unit h d hj] using
      hp (unit L c i,unit L d j)
  simp only [deposit,off,horizontal,vertical,fraction_unit h c hi,fraction_unit h d hj]

theorem off_sum (W : Screen) (P : Site L → Law) :
    ∑ p, off W P p =
      ∑ p, readout (W (horizontal p) (vertical p)) (P p) - W 0 0 0 * P 0 1 := by
  have hx : horizontal (0 : Site L) = 0 := ((folded_origin _).mpr rfl).1
  have hy : vertical (0 : Site L) = 0 := ((folded_origin _).mpr rfl).2
  simp only [off,offPeak_eq,folded_origin,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,hx,hy]

theorem OnGrid.center {W : Screen} {F : Grid} (h : OnGrid n W M r F)
    (hv : ∀ x y k, W x y k ≤ 10) (hm : m ≤ n) (hn : 0 < n) :
    area m F ≤ 4 * (120*n*m + 360000000*(m:ℝ)^2) := by
  have he (c d) : ∑ i ∈ range m, ∑ j ∈ range m, F c d i j ≤
      120*n*m + 360000000*(m:ℝ)^2 := by
    have hh (i) (hi : i ∈ range m) (j) (hj : j ∈ range m) :
        F c d i j ≤ 30*(1/max (point n c i) (point n d j)) + 360000000 := by
      obtain ⟨w,hw,hf⟩ := h c d i j ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm)
      rw [hf,← mul_div_assoc,mul_one]
      exact hw.simple (hv _ _)
    apply (sum_le_sum (fun i hi => sum_le_sum (hh i hi))).trans
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    linarith only [low_sum hn m c d]
  rw [area,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  linarith only [he true true,he true false,he false true,he false false]

end XY.Square.Bands
