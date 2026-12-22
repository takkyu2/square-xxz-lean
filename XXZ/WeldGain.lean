module

public import XXZ.WeldRating

/-!
# A uniform finite-window variational bound for the defect constant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

def offset {m : ℕ} (i : Fin m) : Fin (m+7+1) := ⟨i.val+3,by omega⟩

theorem offset_injective {m} : Function.Injective (offset (m := m)) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

variable (b : α → ℕ → ℤ)

def population (h : ℕ) := (∑ k ∈ Ico 1 h, p.column b k) + p.column b 0 / 2 + p.column b h / 2

theorem subtotal (g : p.Ready) {n} (hl : (p.strip g b n).Legal) (c : ℝ) (h : ℕ) :
    (menu (n+1) c).subtotal (p.strip g b n) h = c * ((n+1:ℝ) * p.population b h) / p.Z := by
  simp only [Menu.subtotal,p.pop b g hl,← sum_div,← mul_sum,population]
  ring

def Earns (g : p.Ready) (h : ℕ) (k : ℝ) :=
  ∀ m : ℕ, ∀ i : Fin m, k ≤ p.Z * rating (p.strip g b (m+7)) h (offset i)

theorem collect (g : p.Ready) {h k} (he : p.Earns b g h k)
    (m : ℕ) (hl : (p.strip g b (m+7)).Legal) (c : ℝ) :
    c * ((m+8:ℝ)*p.population b h) + m*k ≤
      p.Z * (menu (m+7+1) c).score (p.strip g b (m+7)) h := by
  let f := p.strip g b (m+7)
  have hr := ratings (f := f) (h := h) c
  have hu := mul_le_mul_of_nonneg_left hr (p.posZ g).le
  rw [show f = p.strip g b (m+7) from rfl,p.subtotal b g hl,
    mul_add,mul_div_cancel₀ _ (p.posZ g).ne'] at hu
  refine le_trans ?_ hu
  have h₁ : m*k ≤ ∑ i : Fin m, p.Z * rating f h (offset i) := by
    simpa using sum_le_sum (s := univ) (fun i _ => he m i)
  have h₂ : ∑ i : Fin m, rating f h (offset i) ≤ ∑ j, rating f h j := by
    rw [← sum_image (f := rating f h) offset_injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => rate_nn _ _ _)
  rw [← mul_sum] at h₁
  refine add_le_add ?_ (h₁.trans (mul_le_mul_of_nonneg_left h₂ (p.posZ g).le))
  push_cast
  exact le_of_eq (by ring)

theorem beats {c k : ℝ} {h : ℕ} (g : p.Ready) (hh : 2 ≤ h) (hb : Upright b h)
    (hx : ∀ x y, p.M x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0) (he : p.Earns b g h k)
    (gain : c * (h * p.Z / 2 - p.population b h) < k) : c < Csquare := by
  by_contra! hc
  let d := k - c * (h * p.Z / 2 - p.population b h)
  have hd : 0 < d := sub_pos.mpr gain
  obtain ⟨m,hm⟩ := exists_nat_gt ((9*c*h*p.Z/2-8*c*p.population b h)/d)
  rw [div_lt_iff₀ hd] at hm
  obtain ⟨hf,hl⟩ := p.use_strip b g hb hx (m+7)
  have hs := (p.collect b g he m hl c).trans (mul_le_mul_of_nonneg_left
    (joint_bound hc hf hl hh) (p.posZ g).le)
  push_cast at hs
  unfold d at hm
  linarith only [hm,hs]

end Bundle

end XY.Square.Weld
