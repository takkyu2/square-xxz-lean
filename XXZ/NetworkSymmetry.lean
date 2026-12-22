module

public import XXZ.NetworkStrong
public import XXZ.Axes

/-!
# Invariance of the tilted price under Hamiltonian symmetries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources Matrix Pulse.Iso

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}
variable {L : ℕ}

def Sym (e : Equiv.Perm (Site L)) :=
  ∀ t K μ, MovesOp e (hamiltonian t K μ L) (hamiltonian t K μ L)

theorem local_move (e : Equiv.Perm (Site L)) (x : Site L) (a : ℝ) (b : ℂ) :
    MovesOp e (localField x a b) (localField (e x) a b) := by
  have hh (k : Bool) : MovesOp e (ladder x k) (ladder (e x) k) := by
    simpa using MovesOp.word e [(x,k)]
  exact MovesOp.add (MovesOp.smul _ ((hh _).add (hh _)))
    (MovesOp.smul _ (MovesOp.smul _ ((hh _).sub (hh _))))

theorem gen_move {e : Equiv.Perm (Site L)} (he : Sym e)
    (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :
    MovesOp e (Sources.generator p s P X Y) (Sources.generator p s (e ∘ P) X Y) := by
  have hg : MovesOp e (Pin.gen p L) (Pin.gen p L) := by
    rw [Pin.gen,← neg_one_smul ℂ]
    exact MovesOp.add (MovesOp.smul _ (he _ _ _)) (MovesOp.smul _ (.one e))
  have hb : MovesOp e (Sources.background L) (Sources.background L) :=
    by
      unfold Sources.background profile
      refine MovesOp.sum e fun i => ?_
      exact local_move e i _ _
  have ha : MovesOp e (profile P X Y 1) (profile (e ∘ P) X Y 1) :=
    by
      unfold profile
      refine MovesOp.sum (Equiv.refl κ) fun i => ?_
      exact local_move e (P i) _ _
  exact hg.add (MovesOp.smul _ ((MovesOp.smul _ hb).add ha))

theorem peak_move {e : Equiv.Perm (Site L)} {A B : Op (Site L)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : MovesOp e A B) :
    Pin.peak A = Pin.peak B := by
  apply le_antisymm
  · apply Pin.peak_le ha
    intro v hv
    rw [← hh.expectation]
    exact (Pin.peak_spec hb).1 _ ((move_mass ..).trans hv)
  apply Pin.peak_le hb
  intro v hv
  have he : move e (move e.symm v) = v := by
    funext σ
    simp only [move,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact le_trans (le_of_eq (by rw [← hh.expectation (move e.symm v),he]))
    ((Pin.peak_spec ha).1 (move e.symm v) ((move_mass ..).trans hv))

theorem sym_price (d : Regime U p) (J : Marks d κ)
    (e : ∀ i, Equiv.Perm (Site (d.road.L i))) (he : ∀ i, Sym (e i)) (X Y : κ → ℝ) :
    Sources.price d J X Y = Sources.price d (fun i => e i ∘ J i) X Y := by
  have hh : billAt d J X Y = billAt d (fun i => e i ∘ J i) X Y := by
    funext i
    rw [billAt,billAt,Sources.score,Sources.score]
    exact congrArg (· / d.s i) (peak_move (gen_herm ..) (gen_herm ..) (gen_move (he i) _ _ _ _ _))
  rw [Sources.price,Sources.price,hh]

end XY.Square.Network
