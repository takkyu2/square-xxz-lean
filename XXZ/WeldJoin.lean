module

public import XXZ.Weld

/-!
# Reflection of a strip by conditional independence at its final row
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

namespace Trial

variable {f : Trial X} {s t : Tape X}

def joined (f : Trial X) (h : ℕ) :=
  (((f.live ×ˢ f.live).filter fun p => p.1 h = p.2 h).image
    fun p => bindRows h p.1 p.2)

def hinge (f : Trial X) (h : ℕ) (s : Tape X) :=
  if Short (2*h) s then f.amp (half false h s) * f.amp (half true h s) / √(f.row h (s h)) else 0

theorem hinge_nn (f : Trial X) (h) (s) : 0 ≤ f.hinge h s := by
  unfold hinge
  exact ite_nonneg (div_nonneg (mul_nonneg (f.nn _) (f.nn _)) (sqrt_nonneg _)) le_rfl

theorem hinge_sheet (b : Bool) (hs : Short h s) (ht : Short h t) (he : s h = t h) :
    f.hinge h (sheet b h s t) = f.amp s * f.amp t / √(f.row h (s h)) := by
  rw [hinge,ite_eq_left (sheet_short _ _ _ _),sheet_mid _ he]
  have hl := sheet_left b hs he
  have hr := sheet_right b ht he
  cases b
  · change half true _ _ = _ at hr; rw [hl,hr]
  · change half false _ _ = _ at hr; rw [hl,hr,mul_comm]

theorem hinge_good (hf : f.Fits h) (s) : s ∈ f.joined h ↔ 0 < f.hinge h s := by
  rw [joined,mem_image]
  constructor
  · rintro ⟨⟨t,u⟩,ht,rfl⟩
    obtain ⟨⟨ht,hu⟩,he⟩ := (mem_filter.trans (and_congr_left' mem_product)).mp ht
    rw [show bindRows h t u = sheet false h t u from rfl,hinge_sheet false (hf t ht) (hf u hu) he]
    exact div_pos (mul_pos ((f.good t).mp ht) ((f.good u).mp hu)) (sqrt_pos.mpr (f.row_pos h ht))
  intro hs
  rw [hinge] at hs
  split at hs
  next hshort =>
    refine ⟨(half false h s,half true h s),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,by simp⟩,
      bind_half hshort⟩
    · by_contra he; rw [f.dead he,zero_mul,zero_div] at hs; exact lt_irrefl _ hs
    · by_contra he; rw [f.dead he,mul_zero,zero_div] at hs; exact lt_irrefl _ hs
  exact False.elim (lt_irrefl _ hs)

theorem joined_sum (hf : f.Fits h) (b : Bool) (F : Tape X → ℝ) :
    ∑ u ∈ f.joined h, F u = ∑ s ∈ f.live, ∑ t ∈ f.live,
      if s h = t h then F (sheet b h s t) else 0 := by
  have aux : ∑ u ∈ f.joined h, F u = ∑ s ∈ f.live, ∑ t ∈ f.live,
      if s h = t h then F (bindRows h s t) else 0 := by
    rw [joined,sum_image]
    · rw [sum_filter,sum_product]
    rintro ⟨s,t⟩ hj ⟨u,v⟩ hk he
    simp only [mem_coe,mem_filter,mem_product] at hj hk
    dsimp at he
    have hl := congrArg (half false h) he
    have hr := congrArg (half true h) he
    rw [half_bind_left (hf s hj.1.1),half_bind_left (hf u hk.1.1)] at hl
    rw [half_bind_right (hf t hj.1.2) hj.2,half_bind_right (hf v hk.1.2) hk.2] at hr
    exact Prod.ext hl hr
  cases b
  · exact aux
  rw [aux,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [sheet,eq_comm]

theorem hinge_sum (hf : f.Fits h) (b : Bool) (F : Tape X → ℝ) :
    ∑ u ∈ f.joined h, f.hinge h u ^ 2 * F (half b h u) =
      ∑ s ∈ f.live, f.amp s ^ 2 * F s := by
  rw [joined_sum hf b]
  refine sum_congr rfl fun s hs => ?_
  have hh := f.row_pos h hs
  calc
    _ = (f.amp s ^ 2 * F s / f.row h (s h)) *
        ∑ t ∈ f.live, if t h = s h then f.amp t ^ 2 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      by_cases he : s h = t h
      · rw [ite_eq_left he,ite_eq_left he.symm,hinge_sheet b (hf _ hs) (hf _ ht) he,
          sheet_left b (hf _ hs) he,div_pow,mul_pow,sq_sqrt hh.le]
        ring
      rw [ite_eq_right he,ite_eq_right (Ne.symm he),mul_zero]
    _ = _ := by rw [← row_eq,div_mul_cancel₀ _ hh.ne']

def join (hf : f.Fits h) : Trial X where
  live := f.joined h
  amp := f.hinge h
  good := hinge_good hf
  nn := hinge_nn f h
  one := by simpa [f.one] using hinge_sum hf false (fun _ => 1)

theorem join_fits (hf : f.Fits h) : (join hf).Fits (2*h) := by
  intro s hs
  change s ∈ f.joined h at hs
  obtain ⟨p,_,rfl⟩ := mem_image.mp hs
  exact bind_short _ _ _

theorem marginal (hf : f.Fits h) (b) {i} (hi : i ≤ h) (x) :
    (join hf).row (side b h i) x = f.row i x := by
  have he := hinge_sum hf b (fun s => if s i = x then 1 else 0)
  rw [row_eq,row_eq]
  simpa only [join,half,ite_eq_left hi,mul_ite,mul_one,mul_zero] using he

end Trial

end XY.Square.Weld
