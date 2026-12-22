module

public import XXZ.ColorBook

/-!
# Zero expectation of number and energy commutators on the full ground space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {x y : ℕ} {v : List ℕ} {s : Plan} {l r : Terms}

theorem ward (w : World) (A : Op (Site w.L)) :
    ev w.ψ (adOp (∑ i : Site w.L, Dots.spin i .z) A) = 0 := by
  obtain ⟨m,hm⟩ := Poles.has_count w.hl w.ht w.hk w.hg
  have hn : (numOp (Site w.L))ᴴ = numOp (Site w.L) := by
    simp [numOp,Matrix.conjTranspose_sum,hop_adj]
  have he : ev w.ψ (adOp (numOp (Site w.L)) A) = 0 := by
    rw [adOp,ev_sub,← br_ev,← mulVec_mulVec,← hn,← br_adj,hm.eigen,smul_br,map_intCast,
      br_ev,hn,← br_ev w.ψ (A * numOp _),← mulVec_mulVec,hm.eigen,mulVec_smul,br_smul,br_ev,sub_self]
  simp only [Dots.spin,sz_eq,two_smul,sum_sub_distrib,sum_add_distrib]
  rw [sub_ad,linear_ad,ev_sub,ev_add,show ∀ B : Op (Site w.L),
    adOp (∑ _ : Site w.L, (1 : Op (Site w.L))) B = 0 by
      intro B; rw [sum_ad]; simp [adOp],show ev w.ψ 0 = 0 by simp [ev]]
  change ev w.ψ (adOp (numOp _) A) + ev w.ψ (adOp (numOp _) A) - 0 = _
  rw [he,zero_add,sub_zero]

theorem gen_zero (w : World) (A : Op (Site w.L)) :
    ev w.ψ (gen w (ratio w) A) = 0 := by
  have hh := hamiltonian_hermitian w.t w.K (2*w.K) w.L
  rw [gen,actual,ev_smul,adOp,ev_sub,← br_ev,← mulVec_mulVec,← hh,← br_adj,
    w.hg.eigen,smul_br,Complex.conj_ofReal,br_ev,hh,
    ← br_ev w.ψ (A * hamiltonian _ _ _ _),← mulVec_mulVec,w.hg.eigen,
    mulVec_smul,br_smul,br_ev,sub_self,mul_zero]

def axisTerm (a x : ℕ) :=
  let b := singleBit a .z
  emit (unitKey (degree x) (product b (both x))) (parity b (both x))

theorem axisTerm_eq (ha : y < 1024) (x) :
    ∀ᶠ w in large, ∀ d, adOp (ink w (home y) .z) (elem w home d x) =
      rowOp w home d (axisTerm y x) := by
  filter_upwards [commutator home_inj (singleBit y .z) (both x)] with w h d
  rw [single_bit _ _ _ ha,axisTerm]
  rw [emit_eq,elem_value _ _ _ _ (basis_product (single_basis ha _) (both_basis x))]
  rw [show offset .z = 0 from rfl,pow_zero,one_smul,elem,ad_smul,h,smul_comm]

theorem positions (hv : v.Nodup) :
    ∀ᶠ w in large, (v.map (point w ∘ home)).Nodup := by
  have hi : ∀ᶠ w in large, ∀ a ∈ v, ∀ b ∈ v,
      point w (home a) = point w (home b) → home a = home b :=
    all_in fun a _ => all_in fun b _ =>
      (show Tendsto World.L large atTop from tendsto_comap).eventually (project_eventually_eq _ _)
  filter_upwards [hi] with w hw
  exact hv.map_on fun a ha b hb he => home_inj (hw a ha b hb he)

end XY.Square.Dots.Prism
