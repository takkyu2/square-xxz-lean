module

public import XXZ.FaintCost

/-!
# Total-excess limits with two independent filters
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

structure Road (F : Filter ι) (p : Parameters) where
  L : ι → ℕ
  z : ι → Parameters
  far : Tendsto L F atTop
  close : Tendsto z F (𝓝 p)
  zone : ∀ᶠ i in F, Zone (z i).1 (z i).2.1

abbrev Vecs (l : Road F p) := ∀ i, Wave (Site (l.L i))
abbrev Ops (l : Road F p) := ∀ i, Op (Site (l.L i))
abbrev Pts (l : Road F p) := ∀ i, Site (l.L i)

def Road.pulled (l : Road F p) {r : κ → ι} (h : Tendsto r G F) : Road G p :=
  ⟨_,_,l.far.comp h,l.close.comp h,h.eventually l.zone⟩

structure Soft (l : Road F p) (u : Vecs l) : Prop where
  size : ∃ a : ℝ, ∀ᶠ i in F, mass (u i) ≤ a
  zero : Tendsto (fun i => cost (l.z i) (u i)) F (𝓝 0)

def Tiny (l : Road F p) (u : Vecs l) := Tendsto (fun i => mass (u i)) F (𝓝 0)

variable {l : Road F p} {α β : Vecs l}

theorem Soft.pull (h : Soft l α) {r : κ → ι} (hr : Tendsto r G F) :
    Soft (l.pulled hr) (fun i => α (r i)) := by
  obtain ⟨a,ha⟩ := h.size
  exact ⟨⟨a,hr.eventually ha⟩,h.zero.comp hr⟩

theorem Soft.add (h : Soft l α) (g : Soft l β) : Soft l (fun i => α i + β i) := by
  obtain ⟨a,ha⟩ := h.size
  obtain ⟨b,hb⟩ := g.size
  refine ⟨⟨2*(a+b),?_⟩,squeeze_zero (fun i => cost_nn ..) (fun i => cost_add ..) ?_⟩
  · filter_upwards [ha,hb] with i hi hj
    exact (mass_add_le ..).trans (by gcongr)
  simpa using (h.zero.add g.zero).const_mul 2

theorem Soft.smul (h : Soft l α) (z : ℂ) : Soft l (fun i => z • α i) := by
  obtain ⟨a,ha⟩ := h.size
  refine ⟨⟨‖z‖^2*a,?_⟩,?_⟩
  · filter_upwards [ha] with i hi
    rw [mass_smul]
    gcongr
  simp only [cost_scale]
  simpa using h.zero.const_mul (‖z‖^2)

theorem Soft.sub (h : Soft l α) (g : Soft l β) : Soft l (fun i => α i - β i) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Soft.abs (h : Soft l α) : Soft l (fun i => modulus (α i)) := by
  refine ⟨by simpa only [mass_modulus] using h.size,
    squeeze_zero' (Eventually.of_forall fun i => cost_nn ..) ?_ h.zero⟩
  exact l.zone.mono fun i hi => cost_mod hi.pos.le _

end XY.Square.Faint
