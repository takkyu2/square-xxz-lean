module

public import XXZ.PerronOrder

/-!
# Strict positivity of the heat kernel from finite paths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}
variable [DecidableEq I]

def Metzler (A : Matrix I I ℝ) := ∀ i j, i ≠ j → 0 ≤ A i j

def shift (A : Matrix I I ℝ) (x : ℝ) := A + x • (1 : Matrix I I ℝ)

def Path (A : Matrix I I ℝ) (i j : I) := ∃ n : ℕ, 0 < (A^n) i j

theorem Path.refl (A : Matrix I I ℝ) (i : I) : Path A i i := ⟨0,by simp⟩

theorem Path.trans {k : I} (h : Path A i j) (g : Path A j k) (ha : NN A) :
    Path A i k := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  refine ⟨m+n,?_⟩
  rw [pow_add,Matrix.mul_apply]
  exact sum_pos' (fun l _ => mul_nonneg (power_nn ha m _ _) (power_nn ha n _ _))
    ⟨j,mem_univ _,mul_pos hm hn⟩

theorem Metzler.shifted (h : Metzler A) : ∃ c : ℝ, NN (shift A c) := by
  have hh : ∀ᶠ c : ℝ in atTop, ∀ i, -A i i ≤ c :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨c,hc⟩ := hh.exists
  refine ⟨c,?_⟩
  intro i j
  rw [shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · subst j; linarith [hc i]
  rename_i he
  simpa using h i j he

theorem exp_shift (A : Matrix I I ℝ) (s : ℝ) : exp (shift A s) = Real.exp s • exp A := by
  have he := NormedSpace.map_exp (algebraMap ℝ (Matrix I I ℝ))
    (continuous_algebraMap ℝ _) s
  simp only [Algebra.algebraMap_eq_smul_one,← Real.exp_eq_exp_ℝ] at he
  have he' : exp (s • (1 : Matrix I I ℝ)) = Real.exp s • (1:Matrix I I ℝ) := he.symm
  rw [shift,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    he',Matrix.mul_smul,mul_one]

def entry (i j : I) : Matrix I I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun A => A i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    Matrix I I ℝ →ₗ[ℝ] ℝ)

theorem Path.exp_pos (h : Path A i j) (ha : NN A) : 0 < exp A i j := by
  obtain ⟨n,hn⟩ := h
  have hs := (entry i j).hasSum (exp_series_hasSum_exp' (𝕂:=ℝ) A)
  change HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * (A^n) i j) (exp A i j) at hs
  exact lt_of_lt_of_le (mul_pos (by positivity : 0 < (n.factorial:ℝ)⁻¹) hn)
    (le_hasSum hs n (fun k _ => mul_nonneg (by positivity) (power_nn ha k i j)))

theorem Metzler.positive (h : Metzler A)
    (hc : ∀ c : ℝ, NN (shift A c) → ∀ i j, Path (shift A c) i j) :
    Positive (exp A) := by
  obtain ⟨c,he⟩ := h.shifted
  intro i j
  have hp := (hc c he i j).exp_pos he
  rw [exp_shift,Matrix.smul_apply,smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

end XY.Square.Perron
