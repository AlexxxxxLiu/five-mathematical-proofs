import KMeasure
import PrimeCounts

/-! K, necessary direction for representations of an absolute
Galois group. The finite-quotient law, arithmetic realization
and geometric input are explicit hypotheses. Prime densities
are natural densities ordered by absolute ideal norm. -/
open Module MeasureTheory Filter
open scoped Classical Topology ENNReal Pointwise
set_option autoImplicit false
noncomputable section
open NormPrimes AbsoluteSamples EmbedRepresentation ScalarTests CoeffBoundary
namespace KPrimes
variable {F : Type*} [Field F] [NumberField F]
    (s : NormPrimes.Prime F → Field.absoluteGaloisGroup F) (hs : Chebotarev s)
    {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type*}
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W] [FiniteDimensional (PadicAlgCl ℓ) W]
    (σ : PadicAlgCl ℓ ≃+* ℂ)
    (A B : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) V)
    (X Y : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) W)
    {h g : ℕ} (hh : 0 < h) (hv : finrank (PadicAlgCl ℓ) V = 2*g)
    (hw : finrank (PadicAlgCl ℓ) W = 2*h) (R : CancelPair.Reduction A B X Y)
    (ha : Entrywise.ContinuousInBasis A) (hb : Entrywise.ContinuousInBasis B)
    (hx : Entrywise.ContinuousInBasis X) (hy : Entrywise.ContinuousInBasis Y)
    (hin : (shifts A B).Infinite)
    (U : CompactK.Geometry (rep σ.toRingHom X) (rep σ.toRingHom Y) h)
include hs hh hv hw R ha hb hx hy hin U

set_option maxHeartbeats 550000 in
theorem main
    (T P C : Set (NormPrimes.Prime F)) (bad : Finset (NormPrimes.Prime F))
    (ht : ∀ v, v ∉ bad → (A.character (s v) ≠ B.character (s v) ↔ v ∈ T))
    (hp : ∀ v, v ∉ bad → ((A (s v)).charpoly ≠ (B (s v)).charpoly ↔ v ∈ P))
    (hc : ∀ v, v ∉ bad → (count A (s v) ≠ count B (s v) ↔ v ∈ C)) :
    ∃ t p : ℝ, Density T t ∧ Density P p ∧ Density C p ∧
      Density (P \ C) 0 ∧ Density (C \ P) 0 ∧ KProbability.Estimates h g t p := by
  let _ : MeasurableSpace (Field.absoluteGaloisGroup F) := borel _
  have : BorelSpace (Field.absoluteGaloisGroup F) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (Field.absoluteGaloisGroup F) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by
      change (interior (Set.univ : Set (Field.absoluteGaloisGroup F))).Nonempty
      simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀:=K)⟩
  have he := KMeasure.main μ σ A B X Y hh hv hw R hx hy U
  have hz := isClosed_eq (Entrywise.trace A ha) (Entrywise.trace B hb)
  have hz' := AllMoments.closed σ.toRingHom A B hz
  have hc' := isClosed_eq (Entrywise.count A ha) (Entrywise.count B hb)
  have u := TestDensity.trace A B μ hz
  have v := TestDensity.polynomial A B μ hz'
  have hT := AbsoluteSamples.transfer s hs μ u.invariant u.measurable u.boundary T bad ht
  have hP := AbsoluteSamples.transfer s hs μ v.invariant v.measurable v.boundary P bad hp
  obtain ⟨p,hd,h₁,h₂,h₃⟩ := PrimeCounts.transfer s hs A B hc' hin P C bad hp hc
  have heq := tendsto_nhds_unique hd hP
  exact ⟨_,p,hT,hd,h₁,h₂,h₃,by rw [heq]; exact he⟩

#print axioms main
end KPrimes
