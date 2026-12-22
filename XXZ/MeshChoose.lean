module

public import XXZ.MeshStride

/-!
# Selection of an integer stride at two prescribed resolutions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}
variable {s a₀ : ι → ℕ} {A B D : ℕ}

theorem stride_exists (hs : Tendsto s U atTop)
    (ha : ∀ᶠ i in (U : Filter ι), a₀ i ≤ s i)
    (hA : 0 < A) (hB : 0 < B) (hN : 0 < N)
    (hD : 2*B ≤ D) (hk : 2*A ≤ k) :
    ∃ q : ι → ℕ, Fits U s q A (N+D*N) ∧ Fits U s q B (2*N) ∧
      ∀ᶠ i in (U : Filter ι), (A:ℤ) * |(q i:ℤ)*(k*D*N:ℕ)-a₀ i| ≤ s i := by
  let P := k*D*N
  have hP : 0 < P := by
    have hk' : 0 < k := by omega
    have hD' : 0 < D := by omega
    exact Nat.mul_pos (Nat.mul_pos hk' hD') hN
  let q := fun i => a₀ i / P
  have hf {t n : ℕ} (h : t*n ≤ P) : Fits U s q t n := by
    filter_upwards [ha] with i hi
    exact (Nat.mul_le_mul_right (q i) h).trans ((Nat.mul_div_le ..).trans hi)
  have he : D*N ≤ k*D*N := Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨q,hf ?_,hf ?_,?_⟩
  · have hu : N ≤ D*N := Nat.le_mul_of_pos_left _ (by omega)
    calc
      A * (N + D * N) ≤ A * (D * N + D * N) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*A*D*N := by ring
      _ ≤ P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  · rw [show B*(2*N) = 2*B*N by ring]
    exact (Nat.mul_le_mul_right _ hD).trans he
  filter_upwards [hs.eventually (eventually_ge_atTop (A*P))] with i hi
  have h₁ : q i * P ≤ a₀ i := Nat.div_mul_le_self ..
  have h₂ : a₀ i - q i * P < P := by
    rw [Nat.mul_comm (q i),show a₀ i - P*q i = a₀ i % P by
      symm; exact Nat.mod_eq_sub_mul_div ..]
    exact Nat.mod_lt _ hP
  have h₃ : |(q i:ℤ)*P-a₀ i| ≤ P := by
    rw [abs_le,← Nat.cast_mul]
    omega
  exact (mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg A)).trans (by exact_mod_cast hi)

theorem Scale.across (h : Scale d s B b) (hf : Fits U s q B (2*N))
    (hb : 0 ≤ b) (hu : Potential d F 2)
    (x y z : ℤ) (hz : |y-z| ≤ 2*(N:ℤ)) :
    |read q F x y - read q F x z| ≤ b := by
  exact (h.grid_close hf (x:=x) (y:=y) (u:=x) (v:=z) (by simp) (by simpa using hz)).drop hb hu

end XY.Square.Mesh
