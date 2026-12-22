module

public import XXZ.BandsTranspose

/-!
# Subdivision of a dyadic shell into full rectangular blocks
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

abbrev Box := ℕ × ℕ

def stack (s : ℕ) := range s ×ˢ range s
def shell (s : ℕ) := stack (2*s) \ stack s
def orient (z : Box) : Box := (max z.1 z.2,min z.1 z.2)
def wedge (s : ℕ) := (shell s).filter (fun z => z.2 ≤ z.1)

theorem chunks (s n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (s*n), g i = ∑ I ∈ range s, ∑ i ∈ range n, g (I*n+i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

theorem area_stack (s n : ℕ) (F : Grid) :
    area (s*n) F = ∑ z ∈ stack s, area n (shift n z.1 z.2 F) := by
  unfold stack
  rw [sum_product]
  simp only [area,shift]
  conv_rhs =>
    enter [2,I]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs =>
    enter [2,I]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [chunks]
  refine sum_congr rfl fun I _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => chunks s n _

theorem area_shell (s n : ℕ) (F : Grid) :
    area (2*s*n) F - area (s*n) F = ∑ z ∈ shell s, area n (shift n z.1 z.2 F) := by
  have h : stack s ⊆ stack (2*s) := product_subset_product (range_mono (by omega)) (range_mono (by omega))
  rw [shell,sum_sdiff_eq_sub h,area_stack,area_stack]

theorem shell_iff {z : Box} {s : ℕ} :
    z ∈ shell s ↔ s ≤ max z.1 z.2 ∧ max z.1 z.2 < 2*s := by
  rw [shell,Finset.mem_sdiff,stack,stack,Finset.mem_product,Finset.mem_product]
  simp only [mem_range]
  omega

theorem oriented {z : Box} {s : ℕ} (hz : z ∈ shell s) : orient z ∈ wedge s := by
  simp only [wedge,mem_filter,shell_iff,orient] at *
  omega

theorem both_sides {Q : Box → Bill} {s : ℕ}
    (h : ∀ z ∈ wedge s, Parcel P m z.1 z.2 (Q z)) :
    ∀ z ∈ shell s, Parcel P m z.1 z.2 (Q (orient z)) := by
  rintro ⟨i,j⟩ hz
  have ht := h _ (oriented hz)
  rcases le_total i j with hi|hi
  · simpa only [orient,max_eq_right hi,min_eq_left hi] using ht.swap
  simpa only [orient,max_eq_left hi,min_eq_right hi] using ht

end XY.Square.Bands
