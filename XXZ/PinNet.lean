module

public import XXZ.PinShift
public import XXZ.PinFinite

/-!
# Volume-first uniform pin slopes at moving parameters and sites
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
variable {ι : Type*} {U : Ultrafilter ι}

structure Net (U : Ultrafilter ι) (p : Parameters) where
  L : ι → ℕ
  z : ι → Parameters
  far : Tendsto L U atTop
  tends : Tendsto z U (𝓝 p)
  zone : ∀ᶠ i in (U : Filter ι), Zone (z i).1 (z i).2.1

namespace Net

variable (q : Net U p)

def H (i : ι) := gen (q.z i) (q.L i)
def point := speed U q.H (fun _ => W 0)
def patch (n : ℕ) (i : ι) := ∑ x : Site n, W (windowMap (q.L i) n x)

theorem whole : Whole U q.H := q.zone.mono fun _ hi => gen_base hi _

theorem site (j : (i : ι) → Site (q.L i)) :
    speed U q.H (fun i => W (j i)) = q.point := by
  have ht (k : (i : ι) → Site (q.L i)) : Tests U (fun i => W (k i)) 1 :=
    Eventually.of_forall fun _ => probe_W _
  refine tendsto_nhds_unique (q.whole.tend (ht j)) ((q.whole.tend (ht (fun _ => 0))).congr' ?_)
  filter_upwards [(stage_late U).eventually q.zone,(stage_small U).eventually self_mem_nhdsWithin]
    with i hi hs
  exact rate_site hi hs _ _

theorem patch_tests (n : ℕ) : Tests U (q.patch n) (volume n) :=
  Eventually.of_forall fun i => by
    simpa only [card_univ] using! probe_sum univ (windowMap (q.L i) n)

theorem fixed (n : ℕ) : speed U q.H (q.patch n) = volume n * q.point := by
  have hh := q.whole.sum univ (fun i => windowMap (q.L i) n)
  simp only [q.site,sum_const,card_univ,nsmul_eq_mul] at hh
  exact hh

theorem bound (n : ℕ) (hs : 0 < s) {D : ℝ}
    (he : ∀ᶠ i in (U : Filter ι), rate (q.H i) (q.patch n i) s ≤ D) :
    volume n * q.point ≤ D := by
  rw [← q.fixed n]
  exact (q.whole.order (q.patch_tests n)).le ⟨s,hs,he⟩

end Net

end XY.Square.Pin
