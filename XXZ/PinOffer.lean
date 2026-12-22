module

public import XXZ.PinNet

/-!
# A finite-box variational comparison uniform in the exterior volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

def offer (n : ℕ) (s : ℝ) (ω : State) (p : Parameters) (u : Table (Site n)) :=
  volume n * densityEnergy p.1 p.2.1 p.2.2 ω + surface p * (n+3:ℝ) -
    total p.1 p.2.1 p.2.2 n u + s*(2*bias n u)

theorem offer_cont (n : ℕ) (s : ℝ) (ω : State) :
    Continuous (fun i : Parameters × Table (Site n) => offer n s ω i.1 i.2) := by
  unfold offer surface size densityEnergy total XY.total pair countPairs joint bias
  fun_prop

theorem finite_offer (hp : Zone p.1 p.2.1) (hs : 0 < s) (hn : n ≤ L) (hω : TI ω) :
    ∃ u : Table (Site n), Valid u ∧
      rate (gen p L) (∑ i, W (windowMap L n i)) s * s ≤ offer n s ω p u := by
  obtain ⟨v,hv,he⟩ := rate_at (gen_base hp L) (probe_sum univ (windowMap L n)) hs
  let u := pull (embed hn) (pureMoments (Ray.quarter v))
  have hu := (quarter_norm v).trans hv
  refine ⟨u,(pure_valid hu).restrict _,?_⟩
  have hb := replace p hn hω hu (ground p L)
  rw [quarter_energy] at hb
  have hx : (ev v (∑ i, W (windowMap L n i))).re = 2*bias n u :=
    sum_W (windowMap L n) v
  rw [he,gen_ev p hv,hx,add_mul,div_mul_cancel₀ _ hs.ne',offer]
  unfold bottom u
  linarith only [hb]

theorem valid_compact (X : Type) : IsCompact {u : Table X | Valid u} :=
  (table_compact X).of_isClosed_subset valid_closed fun _ h => h.mem

theorem valid_full [Fintype X] {u : Table X} (hu : Valid u) : u ∈ ensembles X := by
  simpa only [Function.Embedding.coe_refl,relabel_id] using hu X (Function.Embedding.refl X)

end XY.Square.Pin
