module

public import XXZ.SourcesRadial

/-!
# Analyticity with an arbitrary real transverse background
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
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

theorem shifted_beam (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y Z : κ → ℝ) (z : ℂ) :
    beam (generator p s P X Z) (along s P Y) z = Pin.gen p L + (s:ℂ) • ((s:ℂ) • background L +
      ∑ i, localField (P i) (X i) (Z i + (Y i:ℂ)*z)) := by
  have he : (∑ i, localField (P i) (X i) (Z i + (Y i:ℂ)*z)) =
      profile P X Z 1 + z • profile P 0 Y 1 := by
    simp only [profile,Finset.smul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [localField,Pi.zero_apply,Complex.ofReal_zero,zero_smul,
        zero_add,mul_one,smul_smul,mul_comm z,add_smul,add_assoc]
  rw [generator,drive,beam,along,he]
  module

theorem shifted_tube (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (h : Cone X Y)
    (Z : κ → ℝ) : Tube (generator p s P X Z) (along s P Y) := by
  refine ⟨gen_herm ..,(drive_tube hp hs P h).hermB,?_⟩
  intro z hz
  rw [shifted_beam,map_add,rot_gen,rot_smul,map_add,rot_smul,map_sum]
  apply (gen_base hp L).ready.add
  apply ready_scale hs
  apply (ready_scale hs (blank_rot L)).add
  apply sum_ready
  intro i
  apply rot_ready
  rw [Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul]
  exact cone_aux (h i) ((Complex.abs_im_le_norm _).trans (by simpa using (Metric.mem_ball.mp hz).le))

theorem shifted_value (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y Z : κ → ℝ) (u : ℝ) :
    beam (generator p s P X Z) (along s P Y) u = generator p s P X (Z + u • Y) := by
  rw [shifted_beam]
  simp only [generator,drive,profile,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,mul_one,mul_comm (u:ℂ)]

theorem exists_shift (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (h : Cone X Y)
    (Z : κ → ℝ) (i : Site L) :
    ∃ F, Smooth 10 F ∧ ∀ x : ℝ, (x:ℂ) ∈ small → F x = moment p s P X (Z + x • Y) i false := by
  obtain ⟨F,hF,hr,_⟩ := (shifted_tube hp hs P h Z).smooth i false
  refine ⟨F,hF,fun x hx => ?_⟩
  rw [hr x hx,moment,mean,cold_eq (shifted_value p s P X Y Z x) _ (gen_herm ..)]

theorem value_shift (d : Regime U p) (J : Marks d κ) (h : Cone X Y)
    (Z : κ → ℝ) (o : Faint.Pts d.road) :
    ∃ f, Smooth 10 f ∧ ∀ x : ℝ, (x:ℂ) ∈ small → f x = value d J X (Z + x • Y) o false := by
  have hh (i) : ∃ f, Zone (d.road.z i).1 (d.road.z i).2.1 → 0 < d.s i →
      Smooth 10 f ∧ ∀ x : ℝ, (x:ℂ) ∈ small → f x =
        sample d J X (Z + x • Y) o false i := by
    by_cases he : Zone (d.road.z i).1 (d.road.z i).2.1 ∧ 0 < d.s i
    · obtain ⟨f,hf⟩ := exists_shift he.1 he.2.le (J i) h Z (o i)
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨0,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose Q hQ using hh
  have hm := (d.road.zone.and d.pos).mono fun i hi => hQ i hi.1 hi.2
  obtain ⟨f,hf,ht⟩ := smooth_limit (hm.mono fun _ hi => hi.1)
  exact ⟨f,hf,fun x hx => tendsto_nhds_unique (ht _ hx)
    ((value_limit d J X (Z + x • Y) o false).congr'
      (hm.mono fun _ hi => (hi.2 _ hx).symm))⟩

end XY.Square.Sources
