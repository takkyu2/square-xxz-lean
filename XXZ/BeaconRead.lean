module

public import XXZ.AzimuthEstimate

/-!
# Local representatives for the polynomial directions and their neutral norm differences
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

def square (R : ℕ) : Spot :=
  (((volume R)⁻¹:ℝ):ℂ) • ∑ i : Site R, Pulse.letter (liftSite R i) false

theorem square_zero (L R : ℕ) : square R L 0 = wide L R false := by
  simp only [square,wide,Pi.smul_apply,Finset.sum_apply,collective,Pulse.letter,shiftMap,zero_add,Function.comp_apply]

theorem square_grade (R : ℕ) : Grade (-1) (square R) :=
  (Grade.sum (F:=fun i : Site R => Pulse.letter (liftSite R i) false)
    univ fun i _ => Grade.single (liftSite R i) false).scale _

def stage (P : Spot) (n : ℕ) : Spot := fun L i => Azimuth.unit (P L i) n

theorem stage_grade (hp : Grade j P) (n : ℕ) : Grade j (stage P n) := by
  induction n with
  | zero =>
    have he : stage P 0 = P := funext fun _ => funext fun _ => unit_zero _
    rwa [he]
  | succ n ih =>
    have h₁ : Grade 0 1 := .atom [] rfl
    have h₂ : Grade 0 (star (stage P n)*stage P n) := by simpa using ih.adj.times ih
    have h₃ := ih.times (h₁.plus ((h₁.sub h₂).scale ((1/2:ℝ):ℂ)))
    rw [add_zero] at h₃
    have he : stage P (n+1) = stage P n * (1+((1/2:ℝ):ℂ) • (1-star (stage P n)*stage P n)) :=
      funext fun _ => funext fun _ => unit_succ _ _
    rwa [he]

def pointer (k : ℕ) := stage (square (Azimuth.size k)) (k^6)
theorem pointer_zero (L k : ℕ) : pointer k L 0 = direction L k := by
  rw [pointer,stage,square_zero]; rfl

theorem pointer_grade (k : ℕ) : Grade (-1) (pointer k) := stage_grade (square_grade _) _

theorem local_of_grade (hp : Grade j P) : PatchOp P := by
  induction hp with
  | zero => exact .zero
  | atom => exact .atom _
  | plus _ _ ha hb => exact .plus ha hb
  | scale _ _ ha => exact .scale ha _

def distance (p : Parameters) (ω : State) (k : ℕ) :=
  √(Pulse.size p.1 p.2.1 p.2.2 ω (pointer k - pointer (k+1)))

theorem distance_same (ha : Agree p.1 p.2.1 p.2.2) (hw : Minimizes p.1 p.2.1 p.2.2 ω)
    (hv : Minimizes p.1 p.2.1 p.2.2 η) (k : ℕ) : distance p ω k = distance p η k := by
  have hh := (pointer_grade k).sub (pointer_grade (k+1))
  have he : Grade 0 (star (pointer k-pointer (k+1)) * (pointer k-pointer (k+1))) := by
    simpa using hh.adj.times hh
  exact congrArg Real.sqrt (he.same hw hv (ha _ _ hw hv))

theorem distance_read (hw : Minimizes t K μ ω) (σ : Series t K μ ω) (k : ℕ) :
    Tendsto (fun i => len ((direction (σ.p i).L k - direction (σ.p i).L (k+1)) *ᵥ (σ.p i).v))
      atTop (𝓝 (distance (t,K,μ) ω k)) := by
  have ht := (σ.mass hw (local_of_grade ((pointer_grade k).sub (pointer_grade (k+1))))
    (fun _ => 0)).sqrt
  simp only [Selection.act,Pi.sub_apply,pointer_zero] at ht
  exact ht

end XY.Square.Beacon
