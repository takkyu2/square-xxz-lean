module

public import XXZ.SourcesConnect
public import XXZ.SourcesLocal

/-!
# Finite collections of marked sites, including coincident labels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def profile (P : κ → Site L) (X Y : κ → ℝ) (z : ℂ) :=
  ∑ i, localField (P i) (X i) ((Y i:ℂ)*z)

def tilt (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :=
  ∑ i, asymmetric (P i) (X i) (Y i*u)

def Cone (X Y : κ → ℝ) := ∀ i, |Y i| ≤ X i
def amount (X : κ → ℝ) := ∑ i, 2*X i

theorem cone_aux (hx : |y| ≤ x) (hu : |u| ≤ 1) : |y*u| ≤ x := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg y) hu).trans hx

theorem sum_ready (H : κ → Op (Site L)) (h : ∀ i, Pin.Ready (H i)) :
    Pin.Ready (∑ i, H i) := by
  have he (S : Finset κ) : Pin.Ready (∑ i ∈ S, H i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      exact (Pin.Push.zero (test (Site L) 1)).ready
    | @insert i S hi ih =>
      rw [sum_insert hi]
      exact (h i).add ih
  exact he univ

theorem sum_size (F : κ → Rop L) (h : ∀ i, Size (F i) n (X i)) :
    Size (∑ i, F i) n (∑ i, X i) := by
  have he (S : Finset κ) : Size (∑ i ∈ S, F i) n (∑ i ∈ S, X i) := by
    induction S using Finset.induction_on with
    | empty => simpa using size_zero L n
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (h i).add ih
  exact he univ

theorem tilt_embed (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    embed (tilt P X Y u) = profile P X Y ((u:ℂ)*Complex.I) := by
  simp only [tilt,profile,map_sum,embed_asymmetric,Complex.ofReal_mul,mul_assoc]

theorem tilt_size (P : κ → Site L) (h : Cone X Y) (hu : |u| ≤ 1) :
    Size (tilt P X Y u) 1 (amount X) :=
  sum_size (X:=fun i => 2*X i) _ fun i => asymmetric_size _ (cone_aux (h i) hu)

theorem profile_herm (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    (profile P X Y u).IsHermitian := by
  rw [profile,IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul,(local_herm ..).eq]

theorem profile_rot (P : κ → Site L) (h : Cone X Y) (hz : z ∈ Response.disk) :
    Pin.Ready (rot (profile P X Y z)) := by
  rw [profile,map_sum]
  apply sum_ready
  intro i
  apply rot_ready
  rw [Complex.im_ofReal_mul]
  exact cone_aux (h i) ((Complex.abs_im_le_norm _).trans (by simpa using (Metric.mem_ball.mp hz).le))

theorem profile_ready (P : κ → Site L) (X : κ → ℝ) (h : ∀ i, 0 ≤ Y i * z.re) :
    Pin.Ready (profile P X Y z) :=
  sum_ready _ fun i => source_ready _ _ (by rw [Complex.re_ofReal_mul]; exact h i)

end XY.Square.Sources
