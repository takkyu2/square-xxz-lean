module

public import XXZ.SwapPhase

/-!
# Transport for every displacement, including across periodic seams
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}

def count (u : Cell) := u.1.natAbs + u.2.natAbs

theorem predecessor (u : Cell) (hn : count u = n+1) :
    ∃ w b, count w = n ∧ (u = w + step b ∨ w = u + step b) := by
  obtain ⟨a,b⟩ := u
  simp only [count] at hn
  by_cases ha : a = 0
  · by_cases hb : 0 < b
    · exact ⟨(a,b-1),true,by simp only [count]; omega,Or.inl (by simp [step])⟩
    exact ⟨(a,b+1),true,by simp only [count]; omega,Or.inr (by simp [step])⟩
  by_cases hb : 0 < a
  · exact ⟨(a-1,b),false,by simp only [count]; omega,Or.inl (by simp [step])⟩
  exact ⟨(a+1,b),false,by simp only [count]; omega,Or.inr (by simp [step])⟩

theorem short (x : Site L) (u : Cell)
    (hF : ∀ w : Cell, count w ≤ count u → ∀ b, (x + project L w,b) ∈ F) :
    Walk F (count u) x (x + project L u) := by
  generalize hn : count u = n at *
  induction n generalizing u with
  | zero =>
    have he : u = 0 := by obtain ⟨a,b⟩ := u; simp [count] at hn; simp [hn.1,hn.2]
    rw [he,project_zero,add_zero]
    exact .stay _
  | succ n ih =>
    obtain ⟨w,b,hw,he⟩ := predecessor u hn
    have hp := ih w hw (fun i hi => hF i (by omega))
    refine hp.cat ?_
    rcases he with he|he
    · refine .put (hF w (by omega) b) (Or.inl ⟨rfl,?_⟩) (.stay _)
      simp [tip,he,add_assoc]
    refine .put (hF u hn.le b) (Or.inr ⟨rfl,?_⟩) (.stay _)
    simp [tip,he,add_assoc]

def factor (t K μ : ℝ) (n : ℕ) := 1 + loss (32*B t K μ) n / t

theorem tight (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1) (hg : FieldGround t K μ h E L ψ)
    (hn : 0 < n) :
    Control ψ (factor t K μ n) (charge (32*B t K μ) t n) := by
  apply control ht hh hh' hg hn
  · have hp := B_pos t K μ
    exact le_add_of_nonneg_right (by unfold loss; positivity)
  rw [factor,add_mul,one_mul,div_mul_cancel₀ _ ht.ne']
  linarith

theorem range_test (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : FieldGround t K μ h E L ψ) (hn : 0 < n) (x : Site L) (u : Cell)
    {v : Wave (Site L)} (hv : mass v ≤ 1) :
    let R := (4 * (factor t K μ n)^2)^(2*count u)
    ‖br v (current x (x + project L u) *ᵥ ψ)‖ ≤
      2 * √(R*(2*(ev v (gapOp t K μ h E L)).re/t)) +
      2 * √(R * charge (32*B t K μ) t n) :=
  absolute ht hh hg hv (by positivity) ((short x u (fun _ _ _ => mem_univ _)).safe
    (tight ht hh hh' hg hn) le_rfl)

end XY.Square.SwapTail
