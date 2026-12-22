module

public import XXZ.FilmBounds
public import XXZ.Sheet.Strip.Rounding

/-!
# Attaching an integer auxiliary certificate to a segment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


def projectRows (e : Row n ≃ Fin m) (x : List ℕ) :=
  (realRect m m 52 (2^50) x).submatrix e id

def small (m : ℕ) (q : List ℕ) := realRect m m 58 (2*2^50) q
def floorBlock (m : ℕ) (z : List ℕ) := realRect m m 58 (2^50) z
def full (m : ℕ) (p q : List ℕ) := boundary (small m q) (realWeight m p)

def applyRows (e : Row n ≃ Fin m) (x : List ℕ) (B : Mat (Fin m)) : Mat (Row n) :=
  projectRows e x * B * (projectRows e x)ᴴ

theorem project_contract (e : Row n ≃ Fin m) (x : List ℕ)
    (hu : (1 - (realRect m m 52 (2^50) x)ᴴ * realRect m m 52 (2^50) x).PosSemidef) :
    (1 - (projectRows e x)ᴴ * projectRows e x).PosSemidef := by
  let U := realRect m m 52 (2^50) x
  have h : (projectRows e x)ᴴ * projectRows e x = Uᴴ * U := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact e.sum_comp (fun k => Uᴴ i k * U k j)
  rw [h]
  exact hu

theorem norm_small (hm : m ≤ 128) {A : Mat (Fin m)}
    (h : ∀ i j, |A i j| ≤ 1/(↑(2^50:ℕ):ℝ)) :
    NormBound A tol := by
  apply SizeBound.norm _ (by norm_num [tol])
  have h₀ : (∑ _ : Fin m, 1 / (↑(2^50:ℕ):ℝ)) ≤ tol := by
    have hu : (m:ℝ) ≤ 128 := by exact_mod_cast hm
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,tol]
    norm_num
    linarith
  exact ⟨fun i => (sum_le_sum (fun j _ => h i j)).trans h₀,
    fun j => (sum_le_sum (fun i _ => h i j)).trans h₀⟩

theorem useData (hm : m ≤ 128) (e : Row n ≃ Fin m)
    {neg : Bool} {p q z x : List ℕ}
    (hu : (1 - (realRect m m 52 (2^50) x)ᴴ * realRect m m 52 (2^50) x).PosSemidef)
    (hp : p.length = m) (ht : weightTest (2^52) p = true)
    (hq : (matrix m m 58 q)ᵀ = parity neg • matrix m m 58 q)
    (hc : ∀ i, ∑ j, |matrix m m 58 q i j| ≤ 22 * (↑(2*(2^50):ℕ):ℤ))
    (h : Interval m 58 58 (2^50) p q 0 m z) :
    TestedAt (applyRows e x (full m p q)) (applyRows e x (small m q))
      (applyRows e x (floorBlock m z)) := by
  have he := project_contract e x hu
  refine ⟨h.certified (by decide) (by omega) hp ht hq hc _ he,?_⟩
  rw [applyRows,applyRows,← Matrix.sub_mul,← Matrix.mul_sub]
  apply NormBound.compress _ _ he
  exact norm_small hm (h.close (by decide) hp ht)

end SquareBand.Film
