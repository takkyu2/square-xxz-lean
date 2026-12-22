module

public import XXZ.SeedTest

/-!
# Uniform convolution on arbitrary unwrapped patches
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

variable {X : Type} [Fintype X] [AddCommGroup X] {g : X → ℝ}

structure Smooth (n : ℕ) (f : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  unit : ∑ x, f x = 1
  bound : ∀ x, f x ≤ 1/(n:ℝ)^2

omit [AddCommGroup X] in
theorem Smooth.square (hf : Smooth n g) : ∑ x, (g x)^2 ≤ 1/(n:ℝ)^2 := by
  calc
    _ ≤ ∑ x, g x * (1/(n:ℝ)^2) := by
      exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hf.bound _) (hf.pos _)
    _ = _ := by rw [← sum_mul,hf.unit,one_mul]

def convolve (S : Finset X) (g : X → ℝ) (x : X) := avg S fun z => g (x-z)

theorem convolution (S : Finset X) (g p : X → ℝ) :
    ∑ x, convolve S g x * p x = avg S fun z => ∑ x, g x * p (x+z) := by
  simp only [convolve,avg,div_mul_eq_mul_div,sum_mul,← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  symm
  apply Fintype.sum_equiv (Equiv.addRight z)
  intro x
  simp

theorem convolve_smooth (S : Finset X) (hs : S.Nonempty) (hc : S.card = m*m)
    (hf : Smooth n g) : Smooth m (convolve S g) := by
  refine ⟨fun x => div_nonneg (sum_nonneg fun _ _ => hf.pos _) (by positivity),?_,?_⟩
  · simpa only [mul_one,hf.unit,avg_const hs] using convolution S g (fun _ => 1)
  intro x
  have he : ∑ z ∈ S, g (x-z) ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f := fun z => g (x-z)) fun _ _ _ => hf.pos _)
    exact le_of_eq ((Equiv.sum_comp (Equiv.subLeft x) g).trans hf.unit)
  rw [convolve,avg,hc,Nat.cast_mul,← sq]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem diffuse (hm : m ≤ L) : (Tile.patch L m).card = m*m := by
  rw [Tile.patch,card_image_of_injOn]
  · exact Tile.grid_card _
  exact fun _ hx _ hy => Tile.at_inj hm (Tile.mem_grid.mp hx) (Tile.mem_grid.mp hy)

theorem populated (hm : 0 < m) (L : ℕ) : (Tile.patch L m).Nonempty :=
  ⟨_,Tile.patch_mem (x:=0) ⟨hm,hm⟩⟩

theorem avg_step (S : Finset X) (hs : S.Nonempty) (g p : X → ℝ)
    (hh : ∀ z ∈ S, a ≤ (∑ x, g x*p (x+z)) + b) :
    a ≤ (∑ x, convolve S g x * p x) + b := by
  rw [convolution]
  have he : avg S (fun z => a - ∑ x, g x * p (x+z)) ≤ b :=
    avg_le hs (fun z hz => sub_le_iff_le_add'.mpr (hh _ hz))
  rw [avg_sub,avg_const hs] at he
  exact sub_le_iff_le_add'.mp he

def point (x : X) (y : X) : ℝ := if y = x then 1 else 0

omit [AddCommGroup X] in
theorem point_smooth (x : X) : Smooth 1 (point x) := by
  refine ⟨fun y => by simp [point]; split <;> simp,by simp [point],fun y => ?_⟩
  simp [point]
  split <;> norm_num

end XY.Square.Seed
