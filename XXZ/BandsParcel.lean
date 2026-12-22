module

public import XXZ.BandsBill
public import XXZ.BandsCollect

/-!
# Pricing a whole tile including both choices of grid endpoint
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

def shift (n I J : ℕ) (F : Grid) : Grid :=
  fun c d i j => F c d (I*n+i) (J*n+j)

def block (n I J : ℕ) (F : Grid) := area n (shift n I J F)/(4*(n:ℝ)^2)

def Parcel (P : Program) (m I J : ℕ) (Q : Bill) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M r F, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 →
    OnGrid (m*n) (screen P) M r F → block n I J F ≤ Q M r + ε

theorem Parcel.weaken {Q R : Bill} (h : Parcel P m I J Q)
    (he : ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → Q M r ≤ R M r) :
    Parcel P m I J R := by
  intro ε hε
  filter_upwards [h ε hε] with n hn M r F hm hr hg
  exact (hn M r F hm hr hg).trans (add_le_add_left (he M r hm hr) _)

theorem subpoint (hn : 0 < n) (hm : 0 < m) (c : Bool) (I i : ℕ) :
    point (m*n) c (I*n+i) = stretch m I (point n c i) := by
  have he : node c (I*n+i) = I*n+node c i := by cases c <;> simp [node,add_assoc]
  rw [point,he,stretch,point]
  push_cast
  field_simp

theorem subindex (hi : I < m) (hj : l < n) : I*n+l < m*n := by
  calc
    _ < (I+1)*n := by rw [add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem no_peak (hm : 0 < m) (hp : 0 < max I J)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 < max (stretch m I x) (stretch m J y) := by
  have := hx.1
  have := hy.1
  unfold stretch
  rcases lt_max_iff.mp hp with h|h
  · exact lt_max_of_lt_left (by positivity)
  exact lt_max_of_lt_right (by positivity)

theorem block_le_sample {g : ℝ → ℝ → ℝ} (hi : I < m) (hj : J < m) (hn : 0 < n)
    (hg : OnGrid (m*n) (screen P) M r F)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ w,
      Sound M r (stretch m I x) (stretch m J y) w →
      offPeak (screen P (stretch m I x) (stretch m J y)) (stretch m I x) (stretch m J y) w ≤ g x y) :
    block n I J F ≤ sample n g := by
  rw [block,sample_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c _ => sum_le_sum fun d _ => sum_le_sum fun i h =>
    sum_le_sum fun j h' => ?_
  obtain ⟨w,hw,hf⟩ := hg c d _ _ (subindex hi (mem_range.mp h)) (subindex hj (mem_range.mp h'))
  simp only [subpoint hn (Nat.zero_lt_of_lt hi)] at hw hf
  rw [shift,hf]
  exact hb _ (point_mem c (mem_range.mp h)) _ (point_mem d (mem_range.mp h')) w hw

end XY.Square.Bands
