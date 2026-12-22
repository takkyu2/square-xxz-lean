module

public import XXZ.GaugeFee

/-!
# Summing two-sided estimates by the weighted quadratic inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

abbrev Height (ι : Type) := Index ι → ℝ
abbrev Entries (ι : Type) := ι → Index ι → Index ι → ℝ

def cash (w : Height ι) (M : ι → Mat ι) : Entries ι := fun e => fee w (M e)

def bill (A : Entries ι) (u : Height ι) := ∑ F, ∑ e, ∑ G, A e F G * u F * u G

def weighed (d u : Height ι) := ∑ F, d F * u F ^ 2

def units (u : Height ι) := ∑ F, (F.card:ℝ) * u F ^ 2

omit [DecidableEq ι] in
theorem bill_mono {A C : Entries ι} {u : Height ι} (hu : ∀ F, 0 ≤ u F)
    (hc : ∀ e F G, A e F G ≤ C e F G) : bill A u ≤ bill C u :=
  sum_le_sum fun F _ => sum_le_sum fun e _ => sum_le_sum fun G _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc e F G) (hu F)) (hu G)

omit [DecidableEq ι] in
theorem bill_add (A C : Entries ι) (u : Height ι) :
    bill (fun e F G => A e F G + C e F G) u = bill A u + bill C u := by
  simp only [bill,add_mul,sum_add_distrib]

omit [DecidableEq ι] in
theorem bill_scale (A : Entries ι) (r : ℝ) (u : Height ι) :
    bill (fun e F G => r * A e F G) u = r * bill A u := by
  simp only [bill,Finset.mul_sum,mul_assoc]

omit [DecidableEq ι] in
theorem interchange (A : Entries ι) :
    ∑ F, ∑ e, ∑ G, A e F G = ∑ G, ∑ e, ∑ F, A e F G := by
  rw [sum_comm,sum_comm (s := (univ : Finset (Index ι))) (t := (univ : Finset ι))]
  exact sum_congr rfl (fun _ _ => sum_comm)

omit [DecidableEq ι] in
theorem bill_bound {A : Entries ι} {u d b : Height ι} {r a : ℝ}
    (hn : ∀ e F G, 0 ≤ A e F G) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hx : 1 ≤ r*a) (hd : ∀ F, u F ≠ 0 → ∑ e, ∑ G, A e F G ≤ d F)
    (hb : ∀ G, u G ≠ 0 → ∑ e, ∑ F, A e F G ≤ b G) :
    bill A u ≤ r * weighed d u + a * weighed b u := by
  have hq (x y : ℝ) : x*y ≤ r*x^2 + a*y^2 := by
    have hp : 0 < r := lt_of_not_ge (fun he => by
      have := le_antisymm he hr; subst r; norm_num at hx)
    apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (r*x-y),sq_nonneg (r*x),sq_nonneg y,
      mul_le_mul_of_nonneg_right hx (sq_nonneg y)]
  have ht (F : Index ι) (e : ι) (G : Index ι) :
      A e F G * u F * u G ≤ r * (A e F G * u F^2) + a * (A e F G * u G^2) := by
    linarith only [mul_le_mul_of_nonneg_left (hq (u F) (u G)) (hn e F G)]
  refine (sum_le_sum (fun F _ => sum_le_sum (fun e _ => sum_le_sum (fun G _ => ht F e G)))).trans ?_
  simp only [sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hr
    apply sum_le_sum
    intro F _
    by_cases hF : u F = 0
    · simp [hF]
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hd F hF) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ ha
  rw [interchange (fun e F G => A e F G * u G^2)]
  apply sum_le_sum
  intro G _
  by_cases hG : u G = 0
  · simp [hG]
  simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb G hG) (sq_nonneg _)

theorem Localized.base (D : ι → Index ι) : Localized D (Walls.base D) :=
  fun _ _ h _ => base_far h _

theorem Localized.error (D : ι → Index ι) (v : Coeff ι) : Localized D (Walls.error D v) :=
  fun _ _ h _ => error_far h _

def remain (B : ℝ) := (16+2*B)*384

theorem Gauge.err_bill (g : Gauge D w p B) {u : Height ι} (hz : u ∅ = 0)
    {a : ℝ} (hp : 0 ≤ a) (ha : a ≤ 1/128) (hc : ∀ e, loadAt (paid w v) D e ≤ 32*a) :
    bill (cash w (error D v)) u ≤ remain B * a * units u := by
  have hb := fun e => g.err_cost ha e (hc e)
  have hr := bill_bound (A := cash w (error D v)) (u := u) (d := fun F => 16*(384*a)*F.card)
    (b := fun G => 2*(384*a)*B*G.card) (fun e F G => g.nn _ _ _) zero_le_one zero_le_one
    (by norm_num) (fun F _ => g.out (.error D v) (by positivity) hb F)
    (fun G hG => g.inward (.error D v) (by positivity) hb
      (nonempty_iff_ne_empty.mpr (fun h => hG (h ▸ hz))))
  refine hr.trans_eq ?_
  simp only [weighed,units,remain,one_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end XY.Square.Walls
