module

public import XXZ.ColorWard

/-!
# Localized identities for total spin and the physical Hamiltonian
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

def axisRow (v : List ℕ) (x : ℕ) := v.flatMap fun i => axisTerm i x

theorem axisRow_eq (hv : v.Nodup) (hy : ∀ a ∈ v, a < 1024) (hh : holds v (both x)) :
    ∀ᶠ w in large, ∀ d, adOp (∑ i : Site w.L, Dots.spin i .z) (elem w home d x) =
      rowOp w home d (axisRow v x) := by
  filter_upwards [positions hv,all_in (fun a ha => axisTerm_eq (hy a ha) x)] with w ht he d
  have hz : (∑ i : Site w.L, adOp (Dots.spin i .z) (elem w home d x)) =
      Dots.total (v.map (point w ∘ home)) (fun i => adOp (Dots.spin i .z) (elem w home d x)) := by
    rw [Dots.total,← List.sum_toFinset _ ht]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ∀ b ∈ v.map home, i ≠ point w b := by
      intro b hb ei
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,ei.symm⟩))
    rw [elem,ad_smul,adOp,(out_string (a:=.z) hh hn).eq,sub_self,smul_zero]
  rw [sum_ad,hz,total_map,rowOp,lin,axisRow,total_flat]
  exact total_eq fun a ha => he a ha d

structure Command where
  rotate : Bool
  config : Plan
  key : ℕ
  head : ℕ

def Command.legal (r : Command) : Bool :=
  holds r.config.vertices (both r.key) &&
   (bif r.rotate then decide r.config.vertices.Nodup &&
      r.config.vertices.all (fun x => Nat.blt x 1024) else valid r.config)

def Command.terms (r : Command) :=
  bif r.rotate then axisRow r.config.vertices r.key else dispatch r.config r.key

theorem Command.zero {r : Command} (h : r.legal) :
    ∀ᶠ w in large, ev w.ψ (rowOp w home (ratio w) r.terms) = 0 := by
  cases r with
  | mk rot s x f =>
    cases rot
    · simp only [legal,Bool.and_eq_true,Bool.cond_false] at h
      filter_upwards [action h.2 h.1 (6,6)] with w hw
      change ev w.ψ (rowOp w (locate (6,6)) (ratio w) (dispatch s x)) = _
      rw [← hw,ev_smul,gen_zero,mul_zero]
    simp only [legal,Bool.and_eq_true,Bool.cond_true,decide_eq_true_eq,List.all_eq_true,Nat.blt_eq] at h
    filter_upwards [axisRow_eq h.2.1 h.2.2 h.1] with w hw
    change ev w.ψ (rowOp w home (ratio w) (axisRow s.vertices x)) = _
    rw [← hw,ward]

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

theorem nil_score (w d) (r : Terms) :
    Dots.total r (score w d (0,1)) = (ev w.ψ (rowOp w home d r)).re := by
  have he : rowOp w home d [(0,1)] = 1 := by
    change (rowOp w home d [(unitKey 0 (0,0),1)]) = _
    simp only [rowOp,lin,total_cons,total_nil,add_zero,Int.cast_one,one_smul]
    have hb : basis (0,0) := ⟨by decide,by decide⟩
    rw [elem_value _ _ _ _ hb,empty,pow_zero,one_smul]
  simpa only [cross,he,conjTranspose_one,one_mul,total_cons,total_nil,add_zero] using
    (cross_eq w d [(0,1)] r).symm

end XY.Square.Dots.Prism
