module

public import XXZ.BeaconLag
public import XXZ.BeaconNeutral

/-!
# Transferring the norm of the delayed current between minimizing states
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

def bondWord (x y : Cell) : Word Cell := [(x,true),(y,false)]

def entry (F : Time.TableFlow) (x : Cell) (s : ℝ) :=
  ((F (bondWord x 0) s (bondWord 0 x)-F (bondWord 0 x) s (bondWord 0 x))-
   (F (bondWord x 0) s (bondWord x 0)-F (bondWord 0 x) s (bondWord x 0))).re

theorem entry_eq (g : Box t K μ) (x : Cell) (s : ℝ) :
    entry (Time.pair g) x s = (br (delayed g x s) (wave g x)).re := by
  rw [wave_pair,flow,Three.flow,conjTranspose_sub,hop_adj,hop_adj,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,ev_sub,ev_sub,ev_sub]
  simp only [entry,Time.pair,Upper.Generating.channel,bondWord,relabel_cons,relabel_nil,
    project_zero,wordOp_cons,wordOp_nil,mul_one,hop]

theorem entry_same {F G : Time.TableFlow} (hf : Euclidean t K μ ω F) (hg : Euclidean t K μ η G)
    (ha : Selection.Agrees ω η) (x : Cell) (hu : 0 ≤ u) : entry F x u = entry G x u := by
  have he (i j k l : Cell) := agrees hf hg ha (bondWord i j) (bondWord k l) rfl rfl hu
  simp only [entry,he]

theorem delay_limit {F : Time.TableFlow} (h : Time.Approximates σ F) (x : Cell) (hu : 0 ≤ u) :
    Tendsto (fun i => mass (delayed (σ.p i) x u)) atTop (𝓝 (entry F x (u+u))) := by
  have hh (a b c d : Cell) := h (bondWord a b) (bondWord c d) (u+u) (add_nonneg hu hu)
  have he := (hh x 0 0 x).sub (hh 0 x 0 x)
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (he.sub ((hh x 0 x 0).sub (hh 0 x x 0)))).congr fun i => ?_
  rw [decay_sq,← entry_eq]
  rfl

theorem transfer (hz : Zone t K) (ha : Agree t K μ) (hw : Minimizes t K μ ω)
    (hη : Minimizes t K μ η) (hs : ∀ i, PureField (σ.p i)) (ht : ∀ i, PureField (τ.p i))
    (hu : 0 ≤ u) (h : ∀ i, mass (delayed (τ.p i) x u) ≤ a) (he : a < b) :
    ∀ᶠ i in atTop, mass (delayed (σ.p i) x u) ≤ b := by
  obtain ⟨F,hF,hf⟩ := Time.orbit hs hz
  obtain ⟨G,hG,hg⟩ := Time.orbit ht hz
  have hh := le_of_tendsto' (delay_limit hg x hu) h
  rw [← entry_same hF hG (ha _ _ hw hη) x (add_nonneg hu hu)] at hh
  exact (delay_limit hf x hu).eventually (ge_mem_nhds (hh.trans_lt he))

end XY.Square.Beacon
