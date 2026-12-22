module

public import XXZ.RillAverage

/-!
# Expansion of the strip action and its contact term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

theorem expand (ψ : Wave (Site L)) (g : SwapTail.Test (Site L))
    (G : Finset (Site L)) (i : Edge L) :
    cost ψ g (flag G i.1) i =
      (if i.1 ∈ G then Pass.static ψ i + 4*Pass.force ψ g i else 0) +
        debit ψ g (stepAt i) := by
  by_cases hi : i.1 ∈ G
  · simpa only [flag,hi,ite_true,cost,strain,one_mul] using Pass.expand ψ g i
  simp only [cost,flag,hi,ite_false,zero_mul,zero_add,debit]

theorem expand_all (ψ : Wave (Site L)) (g : SwapTail.Test (Site L))
    (G : Finset (Site L)) :
    load ψ g G = (∑ x ∈ G, Pass.static ψ (x,false)) +
      4*(∑ x ∈ G, Pass.force ψ g (x,false)) + SwapTail.action ψ univ g := by
  have h₁ (x : Site L) : Pass.static ψ (x,true) = 0 := by simp [Pass.static,Pass.drive]
  have h₂ (x : Site L) : Pass.force ψ g (x,true) = 0 := by simp [Pass.force,Pass.drive]
  rw [load,sum_congr rfl (fun i _ => expand ψ g G i),sum_add_distrib,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,h₁,h₂,mul_zero,zero_add,ite_self]
  rw [← sum_filter,show univ.filter (fun x => x ∈ G) = G by ext; simp,
    sum_add_distrib,← mul_sum]
  rfl

theorem contact (hr : modulus ψ = ψ) (hi : UniformWave ψ) (S : Finset (Site L)) :
    ∑ x ∈ S, Pass.static ψ (x,false) = 2*S.card*XY.G (inBox L ψ) := by
  have hp (σ) : ψ σ = (‖ψ σ‖:ℂ) := congrFun hr.symm σ
  have ha (x) : Pass.static ψ (x,false) = (ev ψ (bond L x false + (bond L x false)ᴴ)).re := by
    rw [ev,Complex.re_sum]
    exact sum_congr rfl fun σ _ => by
      conv_rhs => rw [even_drive,hp σ,hp (stepAt _ σ)]
      simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
  simp only [ha,ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,hi.bond_ev,
    sum_const,nsmul_eq_mul,XY.G]
  ring

end XY.Square.Rill
