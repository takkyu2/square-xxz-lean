module

public import XXZ.StrandWord

/-!
# A Leibniz estimate that preserves the untouched ordered factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

structure Rules (U H : Op X) (C δ : ℝ) : Prop where
  nonneg : 0 ≤ C
  price : 0 ≤ δ
  basic : ∀ A, Letter U A → Pack X 2 4 A
  field : ∀ A, Letter U A → Pack X 3 C (adOp A H)
  exchange : ∀ A, Letter U A → ∀ {k : ℕ} {b : ℝ} {B : Op X}, Pack X k b B →
    Pack X (k+1) (k*δ*b) (adOp A B)

theorem rules (hf : Function.Injective f₁) (hg : Function.Injective f₂)
    (h₁ : 4/pop J ≤ δ) (h₂ : 4/pop Y ≤ δ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (t K μ : ℝ) (hh : |h| ≤ 1) :
    Rules (Cloud.defect a (Cloud.sample f₁ false) (Cloud.sample f₂ false))
      (fieldOp t K μ h L) (16*magnitude t K μ) δ := by
  have he (A B : Op (Site L)) :
      (Cloud.defect a A B)ᴴ = Cloud.defect a B A := by
    simp only [Cloud.defect,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose]
  refine ⟨mul_nonneg (by norm_num) (XY.Square.Near.positive ..).le,
    (div_nonneg (by norm_num) (pop_pos J).le).trans h₁,?_,?_,?_⟩
  · rintro _ (rfl|rfl)
    · exact (defect_pack ha hb _ _).bound (by norm_num)
    rw [he]
    exact (defect_pack ha hb _ _).bound (by norm_num)
  · rintro _ (rfl|rfl)
    · exact defect_field _ _ _ _ _ _ hh
    rw [he]
    exact defect_field _ _ _ _ _ _ hh
  rintro _ (rfl|rfl) k b B h
  · exact defect_local hf hg h₁ h₂ _ h
  rw [he]
  exact defect_local hg hf h₂ h₁ _ h

theorem Run.derive (h : Run U (n+1) A)
    (g : ∀ W, Letter U W → Trail U m k a (adOp W B)) :
    Trail U (m+n) k ((n+1:ℝ)*a) (adOp A B) := by
  induction n generalizing A with
  | zero =>
    cases h with
    | step ha hb =>
      cases hb
      simpa using g _ ha
  | succ n ih =>
    cases h with
    | step ha hb =>
      rw [product_ad]
      have h₁ := (g _ ha).mul hb.trail
      rw [add_zero,mul_one] at h₁
      have h₂ := Trail.step ha (ih hb)
      rw [show (↑(n+1:ℕ)+1:ℝ)*a = a + ((n:ℝ)+1)*a by push_cast; ring,← Nat.add_assoc]
      exact h₁.add h₂

theorem Run.exchange (hr : Rules U H C δ) (h : Run U (n+1) A) (hb : Pack X k b B) :
    Trail U n (k+1) ((n+1:ℝ)*(k*δ*b)) (adOp A B) := by
  simpa using h.derive (fun _ he => (hr.exchange _ he hb).trail U)

end XY.Square.Strand
