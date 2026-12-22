module

public import XXZ.FacetUnion

/-!
# Local tests for the two tails and their independence of the choice of face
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

namespace Layout

variable (p : Layout L N)

variable {m ε s : ℝ}

def below (m ε : ℝ) (v : p.Inner → Bool) := |magnet v| < m-ε
def above (m ε : ℝ) (v : p.Inner → Bool) := m+ε < |magnet v|

omit [NeZero N] in
theorem test_ok (P : ℝ → Prop) : p.Symmetric (fun v => P (magnet v)) := by
  have he (w : p.Inner → p.Inner) (hw : Function.Involutive w) :
      p.Respect (fun v => P (magnet v)) w := by
    intro v
    have hg : magnet (v ∘ w) = magnet v :=
      uniform_comp (fun x => Facet.val (v x)) hw.toPerm
    exact iff_of_eq (congrArg P hg)
  refine ⟨he p.warpx ?_, he p.warpy ?_, he p.warpt ?_⟩
  all_goals intro j; simp [warpx,warpy,warpt]

def Full (t K β s : ℝ) (T : (p.Inner → Bool) → Prop) :=
  event (cycle t K β) (fun v => ∀ i, p.hit T i v) ≤
    Crown.moment t K 0 (N*β) L * Real.exp (-(s*Fintype.card p.Blocks))

structure Tails (t K β m ε s : ℝ) : Prop where
  low : p.Full t K β s (p.below m ε)
  high : p.Full t K β s (p.above m ε)

theorem tails_join (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hs : 0 ≤ s)
    (hf : p.Tails t K β m ε s) :
    Rare (cycle t K β) (Crown.moment t K 0 (N*β) L) (s/2-2*Real.log 2)
      (p.hit (outside m ε)) := by
  have h₁ := p.joint (p.below m ε) (p.test_ok (fun z => |z| < m-ε)) ht hk hb.le hf.low
  have h₂ := p.joint (p.above m ε) (p.test_ok (fun z => m+ε < |z|)) ht hk hb.le hf.high
  have he : p.hit (outside m ε) =
      fun i v => p.hit (p.below m ε) i v ∨ p.hit (p.above m ε) i v := by
    funext i v
    apply propext
    simp only [hit,outside,above,below]
    rw [lt_abs]
    constructor
    · rintro (h|h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    rintro (h|h)
    · exact Or.inr (by linarith)
    exact Or.inl (by linarith)
  rw [he]
  exact Rare.either h₁ h₂ (cycle_nn ht hk hb.le) (Crown.moment_pos ..).le hs

end Layout

end XY.Square.Facet
