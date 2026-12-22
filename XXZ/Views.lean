module

public import XXZ.Degrees

/-!
# Two orientations of the window and the expected count of empty edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset Diag

theorem mean_over {X ι : Type} [Fintype X] (m : Table X) (s : Finset ι)
    (F : ι → Config X → ℝ) :
    mean m (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, mean m (F i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

variable {ω : State}

def coord (r : Bool) (i : I) : Cell :=
  if r then (↑(i.val/6),↑(i.val%6)) else (↑(i.val%6),↑(i.val/6))

theorem coord_inj (r : Bool) : Function.Injective (coord r) := by
  intro i j h
  apply Fin.ext
  cases r <;> simp [coord,Prod.ext_iff] at h <;> omega

def place (r : Bool) : I ↪ Cell := ⟨coord r,coord_inj r⟩

def view (ω : State) (r : Bool) : Table I := pull (place r) ω

theorem view_rep (h : TI ω) (r : Bool) : Rep (view ω r) := h.1.valid.rep (place r)

theorem neighbor (r : Bool) {i j : ℕ} (h : near i j) :
    place r (atI j) = place r (atI i) + step (if j = i+1 then r else !r) := by
  obtain ⟨hi,hj,_,hc⟩ := near_props h
  change coord r (atI j) = coord r (atI i) + _
  have h₀ := atI_val (smallP hi)
  have h₁ := atI_val (smallP hj)
  rcases h with ⟨_,hu⟩|⟨_,hu⟩
  · rw [ite_eq_left hu]
    have hh := hc hu
    cases r <;> simp only [coord,Prod.ext_iff,Prod.fst_add,Prod.snd_add,h₀,h₁,step] <;>
      norm_num <;> omega
  · rw [ite_eq_right (show j ≠ i+1 by omega)]
    cases r <;> simp only [coord,Prod.ext_iff,Prod.fst_add,Prod.snd_add,h₀,h₁,step] <;>
      norm_num <;> omega

theorem admissible (h : HardSquare ω) (r : Bool) (σ : Config I) (hp : 0 < Diag.prob (view ω r) σ) :
    legal (code σ) := by
  apply legal_of
  intro i j hn
  apply forced (view_rep h.1 r) σ hp
  change joint ω (place r (atI i)) (place r (atI j)) = 0
  rw [neighbor r hn,h.2]

theorem motion (h : TI ω) {i j : ℕ} (hn : near i j) :
    2 * pair (view ω false) (atI i) (atI j) + 2 * pair (view ω true) (atI i) (atI j) =
      kinetic ω := by
  have he (r : Bool) : pair (view ω r) (atI i) (atI j) =
      pair ω 0 (step (if j = i+1 then r else !r)) := by
    change pair ω (place r (atI i)) (place r (atI j)) = _
    rw [neighbor r hn,pair_shift h]
  rw [he,he,kinetic,Fintype.sum_bool]
  split <;> simp [pair,corr] <;> ring

theorem count_mean (h : TI ω) (r : Bool) :
    mean (view ω r) (fun σ => (covered (code σ) : ℝ)) = 82 * rho ω := by
  have hx (i : ℕ) (hi : P i) :
      mean (view ω r) (fun σ => (occupied (code σ) i : ℝ)) = rho ω := by
    simp only [occupied,bitP _ hi,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [mean_num (view_rep h r)]
    change pair ω (place r (atI i)) (place r (atI i)) = pair ω 0 0
    simpa using pair_shift h (place r (atI i)) 0
  simp only [covered_frame,Nat.cast_sum,Nat.cast_add]
  rw [mean_over (view ω r) frame (fun e σ =>
    (occupied (code σ) e.1 : ℝ) + (occupied (code σ) e.2 : ℝ))]
  have he (e : Edge) (he : e ∈ frame) :
      mean (view ω r) (fun σ =>
        (occupied (code σ) e.1 : ℝ) + (occupied (code σ) e.2 : ℝ)) = rho ω + rho ω := by
    obtain ⟨hl,hr,_⟩ := near_props (frame_iff.mp he)
    rw [mean_add,hx _ hl,hx _ hr]
  rw [sum_congr rfl he,sum_const,frame_count,nsmul_eq_mul]
  push_cast
  ring

end XY.Square.Price
