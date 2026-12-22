module

public import XXZ.WeldBar

/-!
# The physical trial vector on a rectangular tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

def tone (f : Trial (Bar w)) (h : ℕ) (σ : Config (Board w h)) : ℝ :=
  if H : ∃ u ∈ f.live, look h u = σ then f.amp H.choose else 0

def state (f : Trial (Bar w)) (h : ℕ) : Wave (Board w h) := fun σ => tone f h σ

theorem tone_nn (f : Trial (Bar w)) (h σ) : 0 ≤ tone f h σ := by
  unfold tone
  split
  · apply f.nn
  exact le_rfl

theorem positive (f : Trial (Bar w)) (h) : Blocks.positive (state f h) :=
  fun _ => ⟨_,tone_nn _ _ _,rfl⟩

theorem tone_at (hf : f.Fits h) (hl : f.Legal) (hs : s ∈ f.live) :
    tone f h (look h s) = f.amp s := by
  have he : ∃ u ∈ f.live, look h u = look h s := ⟨s,hs,rfl⟩
  rw [tone,dite_eq_left he,separates hf hl he.choose_spec.1 hs he.choose_spec.2]

theorem tone_sum (hf : f.Fits h) (hl : f.Legal)
    (F : Config (Board w h) → ℝ → ℝ) (hF : ∀ σ, F σ 0 = 0) :
    ∑ σ, F σ (tone f h σ) = ∑ s ∈ f.live, F (look h s) (f.amp s) := by
  rw [← sum_subset (s₁ := f.live.image (look h)) (subset_univ _) (by
    intro σ _ hσ
    rw [tone,dite_eq_right (mt mem_image.mpr hσ),hF]),sum_image (separates hf hl)]
  exact sum_congr rfl fun s hs => by rw [tone_at hf hl hs]

theorem normal (hf : f.Fits h) (hl : f.Legal) : mass (state f h) = 1 := by
  simp only [mass,state,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (tone_sum hf hl (fun _ r => r^2) (by simp)).trans f.one

theorem population (hf : f.Fits h) (hl : f.Legal) (x : Board w h) :
    pair (pureMoments (state f h)) x x =
      ∑ s ∈ f.live, (if s x.2.val x.1 = 1 then 1 else 0 : ℝ) * (f.amp s)^2 := by
  rw [number_pair]
  simp only [state,Complex.norm_real,Real.norm_eq_abs,sq_abs,ite_mul,one_mul,zero_mul]
  simpa only [look,decide_eq_true_eq] using
    tone_sum hf hl (fun σ a => if σ x then a^2 else 0) (by simp)

theorem blank {x : Board w h} (hx : ∀ s ∈ f.live, s x.2.val x.1 = 0) :
    pureMoments (state f h) [(x,true),(x,false)] = 0 := by
  rw [pureMoments,hop_word,ev]
  refine sum_eq_zero fun σ _ => ?_
  rw [number_action]
  by_cases he : ∃ s ∈ f.live, look h s = σ
  · obtain ⟨s,hs,rfl⟩ := he
    simp [look,hx _ hs]
  simp only [state,tone,dite_eq_right he,Complex.ofReal_zero,map_zero,zero_mul]

theorem excluded {x y : Board w h}
    (hx : ∀ s ∈ f.live, s x.2.val x.1 = 0 ∨ s y.2.val y.1 = 0) :
    joint (pureMoments (state f h)) x y = 0 := by
  rw [joint_number]
  refine sum_eq_zero fun σ _ => ?_
  by_cases he : ∃ s ∈ f.live, look h s = σ
  · obtain ⟨s,hs,rfl⟩ := he
    rcases hx _ hs with e|e <;> simp [look,e]
  simp [state,tone,he]

theorem seam_zero (x : Board w h) (a : Bool) (hx : ∀ s ∈ f.live, s x.2.val x.1 = 0) :
    joint (tile (state f h)) (origin x) (origin x + step a) = 0 := by
  by_cases he : high (w+1) (h+2) (origin x + step a) = 0
  · have he' : origin (low (w+1) (h+2) (origin x + step a)) = origin x + step a := by
      simpa [he,show chunk (w+1) (h+2) 0 = 0 by ext <;> simp [chunk]] using
        Blocks.split (w+1) (h+2) (origin x + step a)
    rw [← he',tile_same]
    exact excluded fun s hs => Or.inl (hx s hs)
  rw [joint,(tile_seam _ _ _ he).2,blank (x := x) hx,zero_mul,Complex.zero_re]

theorem independent (hf : f.Fits h) (hl : f.Legal) : HardSquare (avg (state f h)) := by
  apply tile_hard (normal hf hl)
  rintro ⟨x,y⟩ (_|_)
  · by_cases hx : x.val+1 < w+1
    · let x' : Fin (w+1) := ⟨x.val+1,hx⟩
      rw [show origin (x,y) + step false = origin (x',y) by ext <;> simp [origin,step,x'],tile_same]
      exact excluded fun s hs => ((hl s hs).1 y.val).2.2 x x' rfl
    exact seam_zero _ _ fun s hs => by
      rw [show x = Fin.last w by apply Fin.ext; simp; omega]
      exact ((hl s hs).1 y.val).2.1
  by_cases hy : y.val+1 < h+2
  · let y' : Fin (h+2) := ⟨y.val+1,hy⟩
    rw [show origin (x,y) + step true = origin (x,y') by ext <;> simp [origin,step,y'],tile_same]
    exact excluded fun s hs => (hl s hs).2 y.val x
  exact seam_zero _ _ fun s hs => by
    change s y.val x = 0
    rw [hf s hs y.val (by omega),Pi.zero_apply]

end XY.Square.Weld
