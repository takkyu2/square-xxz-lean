module

public import XXZ.PierParity

/-!
# Embedding a probe constant on horizontal dimers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) {q : Site L → ℝ}

def Dimer (q : Site L → ℝ) := ∀ x, left x → q x = q (tip (x,false))

def bonds (q : Site L → ℝ) (e : Edge L) :=
  if e.2 = false ∧ left e.1 then q e.1 else 0

theorem force_value (hq : Dimer q) (σ : Config (Site L)) :
    force ho (forceAt ho (bonds q)) (dye ho σ) = Canal.dot ho q σ := by
  rw [force,Fintype.sum_prod_type,Canal.dot,← neighbors_sum ho (fun x => q x * Canal.current ho σ x)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : left x
  · simp only [Fintype.sum_bool,forceAt,bonds,hx,and_true,Bool.true_eq_false,
      ite_false,mul_zero,zero_mul,zero_add,ite_true,reading,dye_dye,Canal.current,
      Frost.sign_tip,Int.cast_neg]
    rw [← hq x hx]
    ring
  simp [forceAt,bonds,hx]

def gate (ho : 2 ∣ L+3) (q : Site L → ℝ) (h : Edge L → ℝ)
    (T : Finset (Record L)) (U : Finset (Site L)) :=
  probe ho (bonds q) h T U

theorem linear (hq : Dimer q) (h : Edge L → ℝ) (T : Finset (Record L)) (U : Finset (Site L)) :
    Canal.Linear (gate ho q h T U) ho q h :=
  ⟨force_value ho hq,probe_f ho _ h T U⟩

end XY.Square.Pier
