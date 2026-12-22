module

public import XXZ.FacetMajor

/-!
# Exact change of variables from colored records to staggered spin tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

open scoped ComplexOrder

def proto (t K δ : ℝ) (v : Film L N) :=
  ∑ u : Story L N, if Compatible u v then Crown.price t K δ u else 0

theorem proto_le (ht : 0 < t) (hk : 2*t < K) (hb : 0 ≤ β) (v : Film L N) :
    proto t K β v ≤ cycle t K β v := by
  have he : (proto t K β v : ℂ) = ∏ i, mesh t K β L (v i) (v (i+1)) := by
    simp only [proto,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,film_eq]
  have h (σ τ : Config (Site L)) : 0 ≤ mesh t K β L σ τ := by
    simpa [Disk.dt] using mesh_nn ht hk hb L 1 σ τ
  have hp : (proto t K β v : ℂ) ≤ (cycle t K β v : ℂ) := by
    rw [he,cycle,Complex.ofReal_prod]
    simp_rw [slice_cast ht hk hb]
    exact Finset.prod_le_prod₀ (fun _ _ => h _ _) fun _ _ => mesh_le ht hk hb _ _
  exact (Complex.le_def.mp hp).1

theorem colored_sum (ho : 2 ∣ L+3) (u : Story L N) (F : Film L N → ℝ) :
    (∑ f : Component u → Bool, F (paint ho (color u f))) =
      ∑ v, if Compatible u v then F v else 0 := by
  rw [← Equiv.sum_comp (paint ho) (fun v => if Compatible u v then F v else 0)]
  simp_rw [valid_iff]
  rw [← Finset.sum_filter]
  refine Fintype.sum_equiv (colors u) _ (fun v => F (paint ho v.val)) (fun _ => rfl) |>.trans ?_
  exact (Finset.sum_subtype (p:=Crown.Valid u) (univ.filter (Crown.Valid u)) (fun v => by simp) (fun v => F (paint ho v))).symm

def share {D : Type} [Fintype D] (s : D → Prop) :=
  (∑ d, if s d then (1:ℝ) else 0) / Fintype.card D

theorem transfer (ho : 2 ∣ L+3) (t K δ : ℝ) (E : Film L N → Prop) :
    Crown.total t K δ (fun u => share fun f => E (paint ho (color u f))) = event (proto t K δ) E := by
  have he (u : Story L N) : Crown.weight t K δ u * share (fun f => E (paint ho (color u f))) =
      ∑ v, if E v then (if Compatible u v then Crown.price t K δ u else 0) else 0 := by
    have hc : (Fintype.card (Component u → Bool):ℝ) = 2^pieces u := by
      simp [pieces,Nat.card_eq_fintype_card]
    rw [share,Crown.weight,hc,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    rw [colored_sum ho u (fun v => if E v then 1 else 0),Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [Crown.total]
  simp_rw [he]
  rw [sum_comm,event]
  exact sum_congr rfl fun v _ => by by_cases h : E v <;> simp [proto,h]

end XY.Square.Facet
