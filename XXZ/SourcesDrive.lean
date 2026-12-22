module

public import XXZ.SourcesBlank

/-!
# Tilted XXZ generator with marked transverse probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def drive (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (z : ℂ) :=
  Pin.gen p L + (s:ℂ) • ((s:ℂ) • background L + profile P X Y z)

def generator (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) := drive p s P X Y 1

def along (s : ℝ) (P : κ → Site L) (Y : κ → ℝ) := (s:ℂ) • profile P 0 Y 1

theorem rot_gen (p : Parameters) (L : ℕ) : rot (Pin.gen p L) = Pin.gen p L := by
  simp only [Pin.gen,hamiltonian,interaction,densityBond,bond,hop_adj,map_add,map_neg,map_sub,
    map_sum,map_mul,map_one,rot_smul,rot_pair]

theorem drive_herm (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    (drive p s P X Y u).IsHermitian := by
  have hh : (Pin.gen p L).IsHermitian :=
    (hamiltonian_hermitian ..).neg.add (by simp [IsHermitian])
  exact hh.add (herm_scaled ((herm_scaled (blank_herm L) s).add (profile_herm ..)) s)

theorem gen_herm (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :
    (generator p s P X Y).IsHermitian := by
  simpa only [generator,Complex.ofReal_one] using drive_herm p s P X Y 1

theorem ready_scale (hs : 0 ≤ s) (h : Pin.Ready H) : Pin.Ready ((s:ℂ) • H) := by
  rw [Complex.coe_smul]
  exact h.scale hs

theorem drive_ready (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L)
    (X : κ → ℝ) (hy : ∀ i, 0 ≤ Y i*z.re) : Pin.Ready (drive p s P X Y z) :=
  (gen_base hp L).ready.add (ready_scale hs
    ((ready_scale hs (blank_ready L)).add (profile_ready P X hy)))

theorem drive_beam (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (z : ℂ) :
    beam (generator p s P X 0) (along s P Y) z = drive p s P X Y z := by
  have he : profile P X Y z = profile P X 0 1 + z • profile P 0 Y 1 := by
    simp only [profile,Finset.smul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [localField,Pi.zero_apply,Complex.ofReal_zero,zero_smul,
      add_zero,zero_add,mul_one,smul_smul,mul_comm z]
  rw [generator,drive,beam,along,drive,he]
  module

theorem drive_tube (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (h : Cone X Y) :
    Tube (generator p s P X 0) (along s P Y) := by
  refine ⟨gen_herm ..,?_,?_⟩
  · apply herm_scaled
    simpa only [Complex.ofReal_one] using profile_herm P 0 Y 1
  intro z hz
  rw [drive_beam,drive,map_add,rot_gen,rot_smul,map_add,rot_smul]
  exact (gen_base hp L).ready.add (ready_scale hs
    ((ready_scale hs (blank_rot L)).add (profile_rot P h hz)))

theorem drive_value (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) (u : ℝ) :
    drive p s P X Y u = generator p s P X (u • Y) := by
  simp only [drive,generator,profile,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    mul_one,mul_comm (u:ℂ)]

end XY.Square.Sources
