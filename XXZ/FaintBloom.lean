module

public import XXZ.FaintScalar

/-!
# The box-first order for fixed local observables and then expanding windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def rounds (F : Filter ι) := (atTop : Filter ℕ).curry F

theorem first (F : Filter ι) : Tendsto Prod.snd (rounds F) F :=
  Tendsto.curry (f:=fun (_ : ℕ) (i : ι) => i) (Eventually.of_forall fun _ => tendsto_id)

theorem last (F : Filter ι) : Tendsto Prod.fst (rounds F) atTop := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S hs
  rw [rounds,eventually_curry_iff]
  exact (eventually_mem_set.mpr hs).mono fun _ hx => Eventually.of_forall fun _ => hx

theorem out {Y : Type} {f : ι → Y} {G : Filter Y} (h : Tendsto (fun i => f i.2) (rounds F) G) :
    Tendsto f F G := by
  intro S hs
  exact (eventually_curry_iff.mp (show ∀ᶠ i in rounds F, f i.2 ∈ S from h hs)).exists.choose_spec

abbrev Road.next (l : Road F p) : Road (rounds F) p :=
  ⟨fun i => l.L i.2,fun i => l.z i.2,l.far.comp (first F),l.close.comp (first F),(first F).eventually l.zone⟩
def Road.loc (l : Road F p) (x : Cell) (i : ι) := project (l.L i) x
def Road.mean (l : Road F p) (i : ℕ × ι) := wide (l.L i.2) i.1 false

theorem Road.scope (l : Road F p) : Scope l.next Prod.fst :=
  ⟨last F,eventually_curry_iff.mpr (Eventually.of_forall fun R =>
    l.far.eventually (eventually_ge_atTop R))⟩

def raised (l : Road F p) (α : Vecs l) : Vecs l.next := fun i => α i.2

structure Bloom (l : Road F p) (α : Vecs l) : Prop where
  full : ∀ x, MaxAt l α (l.loc x)
  real : ∀ᶠ i in F, Upper.Plain (α i)

theorem Bloom.soft (h : Bloom l α) : Soft l α := (h.full 0).soft
theorem Bloom.unit (h : Bloom l α) : ∀ᶠ i in F, mass (α i) = 1 := (h.full 0).unit

theorem Bloom.concentrate (h : Bloom l α) (ht : 0 < p.1) :
    Tiny l.next (fun i => l.mean i *ᵥ α i.2 - (half p:ℂ) • α i.2) ∧
    Tiny l.next (fun i => (l.mean i)ᴴ *ᵥ α i.2 - (half p:ℂ) • α i.2) := by
  apply l.scope.scalar ht (h.soft.pull (first F)) ((first F).eventually h.unit)
  refine Tendsto.curry (f:=fun (R : ℕ) i => (ev (α i) (wide (l.L i) R false)).re)
    (Eventually.of_forall fun R => ?_)
  have hu := (tendsto_finsetSum univ fun x _ => (h.full (liftSite R x)).reaches).const_mul
    (volume R)⁻¹
  rw [sum_const,card_univ,nsmul_eq_mul,← volume,inv_mul_cancel_left₀ (volume_pos R).ne'] at hu
  simp only [wide,collective,ev_smul,Complex.re_ofReal_mul,ev_sum,Complex.re_sum]
  exact hu

end XY.Square.Faint
