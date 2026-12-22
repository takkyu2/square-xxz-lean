module

public import XXZ.FilmSite

/-!
# Physical coefficients after staggered rotation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open XY XY.Square

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {L : ℕ} {t K : ℝ}


def coef (t K : ℝ) : Weights := fun a => if a = 0 then K else 2*t

theorem coef_nonneg (ht : 0 ≤ t) (hk : 0 ≤ K) (a : Axis) : 0 ≤ coef t K a := by
  unfold coef; split <;> positivity

def frame (ht : 0 ≤ t) (hk : 0 ≤ K) : XY.Square.Bath.Frame :=
  ⟨2*t,2*t,K,0,0,1,by positivity,by positivity,hk,by norm_num⟩

def loadGrid (L : ℕ) : Mat (Grid (L+3) (L+3)) →+* Op (Site L) :=
  (emb _).comp (move (flat L)).toRingHom

theorem load_scale (L : ℕ) (A : Mat (Grid (L+3) (L+3))) (c : ℝ) :
    loadGrid L (c • A) = (c : ℂ) • loadGrid L A := by
  change emb _ (move (flat L) (c • A)) = _
  rw [map_smul,emb_scale]
  rfl

theorem load_spin (p h : Fin (L+3)) :
    loadGrid L (sideSpin p h 0) = pauliZ ((h,p) : Site L) ∧
    loadGrid L (sideSpin p h 1) = pauliX ((h,p) : Site L) ∧
    loadGrid L (sideSpin p h 2) = -skewY ((h,p) : Site L) := by
  have he := read_letters ((h,p) : Site L)
  simp only [atOne_op] at he
  have e (A) : loadGrid L A = emb _ (move (flat L) A) := rfl
  simp only [e,sideSpin]
  simp only [flat_action]
  exact he

theorem load_edge (ht : 0 ≤ t) (hk : 0 ≤ K) (v : Wave (Site L))
    (p q h l : Fin (L+3)) :
    (ev v (loadGrid L (edge (coef t K) p q h l))).re =
      XY.Square.Bath.base (frame ht hk) v (h,p) (l,q) := by
  have e (p h : Fin (L+3)) := load_spin (L := L) p h
  rw [edge,Fin.sum_univ_three]
  have mul (A B : Mat (Grid (L+3) (L+3))) : loadGrid L (A * B) = loadGrid L A * loadGrid L B :=
    map_mul _ _ _
  simp only [map_add,load_scale]
  simp only [mul]
  simp only [(e _ _).1,(e _ _).2.1,(e _ _).2.2,neg_mul,mul_neg,
    neg_neg,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,XY.Square.Bath.base,
    frame,XY.Square.Bath.obs,XY.Square.Bath.at_Z]
  simp only [coef,show (1:Axis) ≠ 0 by decide,show (2:Axis) ≠ 0 by decide,ite_true,ite_false]
  unfold XY.Square.Bath.Probe.atSite
  ring

end SquareBand.Film
