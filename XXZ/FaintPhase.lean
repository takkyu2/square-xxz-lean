module

public import XXZ.FaintBend

/-!
# Phase equality for soft vectors with locally maximally polarized moduli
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

def read (l : Road F p) (α : Vecs l) (x : Cell) (i : ι) :=
  (ev (α i) (ladder (l.loc x i) false)).im

theorem Soft.phase_test (h : Soft l α) (ht : 0 < p.1) (hm : 0 < half p)
    (ha : Bloom l (fun i => modulus (α i))) (hs : 0 < s) (x : Cell) :
    ∀ᶠ i in rounds F,
      |s*half p*read l α x i.2 -
        (half p - half p * (br (bent (α i.2) (l.mean i) s) (modulus (α i.2))).re)| ≤
        4*(s*half p)^2 := by
  let z : ℂ := Complex.I*s
  have hu : Soft l.next (raised l α) := h.pull (first F)
  have hv := hu.mild.add ((l.scope.ad hu).smul z)
  have he := ha.next.test ht hm hv x
  have h₁ := (ha.full x).reaches.comp (first F)
  have hx := h.matching (by simpa only [mass_modulus] using ha.unit) ht x
  have hy := (ha.concentrate ht).1
  unfold Tiny at hy
  have hh := (hx.add hy.sqrt).const_mul s
  rw [Real.sqrt_zero,add_zero,mul_zero] at hh
  have hd : 0 < (s*half p)^2 := by positivity
  filter_upwards [(first F).eventually ha.unit,
    hh.eventually (ge_mem_nhds hd),he.eventually (Icc_mem_nhds (neg_lt_zero.mpr hd) hd),
    h₁.eventually (Icc_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd))]
    with i hi hj hk hl
  rw [mass_modulus] at hi
  let a := modulus (α i.2)
  let b := bent (α i.2) (l.mean i) s
  let P := ladder (l.loc x i.2) false
  let d := (s*half p)^2
  have hq := bend_site (α i.2) (l.mean i) (l.loc x i.2) hi hs.le hm.le
  change s*(mismatch (α i.2) (l.loc x i.2) (l.mean i) +
    √(mass (l.mean i *ᵥ a - (half p:ℂ) • a))) ≤ d at hj
  change (br b (P *ᵥ a)).re - half p*(br b a).re ∈ Set.Icc (-d) d at hk
  change (ev a P).re ∈ Set.Icc (half p-d) (half p+d) at hl
  change |(br b (P *ᵥ a)).re - (ev a P).re + s*half p*read l α x i.2| ≤ _ at hq
  rw [abs_le] at hq ⊢
  constructor <;> linarith only [hj,hk.1,hk.2,hl.1,hl.2,hq.1,hq.2]

theorem Soft.phase (h : Soft l α) (ht : 0 < p.1) (hm : 0 < half p)
    (ha : Bloom l (fun i => modulus (α i))) (x y : Cell) :
    Tendsto (fun i => read l α x i - read l α y i) F (𝓝 0) := by
  apply out
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := ε/(16*half p)
  have hs : 0 < s := by unfold s; positivity
  have hv : 16*(s*half p) = ε := by unfold s; field_simp
  filter_upwards [h.phase_test ht hm ha hs x,h.phase_test ht hm ha hs y] with i hi hj
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [abs_le] at hi hj
  have hu := sq_pos_of_pos (mul_pos hs hm)
  constructor <;> apply lt_of_mul_lt_mul_left _ (mul_pos hs hm).le <;>
    linarith only [hi.1,hi.2,hj.1,hj.2,hu,congrArg (fun r => s * half p * r) hv]

end XY.Square.Faint
