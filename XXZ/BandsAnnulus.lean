module

public import XXZ.BandsShell

/-!
# Uniform control of the discrete annulus by its triangular data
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
  {N D S R : ℕ} {Q : Box → Bill} {A : Bill}

def tariff (m S : ℕ) (Q : Box → Bill) : Bill :=
  fun M r => (∑ z ∈ shell S, Q (orient z) M r) / (m:ℝ)^2

def Covers (P : Program) (m S : ℕ) (Q : Box → Bill) :=
  ∀ z ∈ wedge S, Parcel P m z.1 z.2 (Q z)

theorem size_shell (hs : 2*S ≤ m) : ((shell S).card:ℝ) ≤ (m:ℝ)^2 := by
  have h : shell S ⊆ stack m :=
    sdiff_subset.trans (product_subset_product (range_mono hs) (range_mono hs))
  have hh := card_le_card h
  rw [stack,card_product,card_range] at hh
  rw [sq]
  exact_mod_cast hh

theorem shell_charge (hn : 0 < n) (hm : 0 < m) (hs : 2*S ≤ m) (he : 0 < v)
    (hb : ∀ z ∈ shell S, block n z.1 z.2 F ≤ Q (orient z) M r + v) :
    area (2*S*n) F - area (S*n) F ≤ 4*((m:ℝ)*n)^2 * (tariff m S Q M r + v) := by
  have hr : (0:ℝ) < m := by positivity
  have hh := sum_le_sum hb
  simp only [block,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*n^2)] at hh
  rw [area_shell,tariff]
  refine hh.trans ?_
  calc
    _ ≤ ((∑ z ∈ shell S, Q (orient z) M r) + (m:ℝ)^2*v)*(4*n^2) :=
      mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_right (size_shell hs) he.le) _) (by positivity)
    _ = _ := by field_simp

theorem Covers.annulus (h : Covers P m S Q) (hm : 0 < m) (hs : 2*S ≤ m)
    (he : 0 < v) :
    ∀ᶠ n in atTop, ∀ M r F, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 →
      OnGrid (m*n) (screen P) M r F →
      area (2*S*n) F - area (S*n) F ≤
        4*((m:ℝ)*n)^2 * (tariff m S Q M r + v) := by
  have hh : ∀ᶠ n in atTop, ∀ z ∈ shell S, ∀ M r F, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 →
      OnGrid (m*n) (screen P) M r F → block n z.1 z.2 F ≤ Q (orient z) M r + v :=
    (eventually_all_finset _).mpr (fun z hz => both_sides h z hz v he)
  filter_upwards [hh,eventually_gt_atTop 0] with n hu hn M r F hh hr hg
  exact shell_charge hn hm hs he (fun z hz => hu z hz _ _ _ hh hr hg)

end XY.Square.Bands
