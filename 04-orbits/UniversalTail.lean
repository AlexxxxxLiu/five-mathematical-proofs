import TorusTail
import LeventScale
import QuadraticBound

/-! Unconditional conclusions for the matched three-axis model.
The single exceptional set includes every choice of sampling prime. -/
noncomputable section
namespace TimeLine
open Filter

theorem finite_exceptions : exceptions.Finite := finite_by_scale scale_available

theorem every_sampling_prime :
    ∀ᶠ c : ℕ in atTop,∀ a b,0<a → a≤b → b≤c → EveryBase a b c :=
  every_large scale_available

theorem bounded_witnesses :
    ∀ᶠ c : ℕ in atTop, ∀ a b E, 0<a → a≤b → b≤c → 0<E → E^1024≤4*c →
      Spans (reservoir (triple a b c) orderCap E) :=
  reservoir_theorem scale_available

theorem robust_support (M : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k : Three,Box M k → k≠0 → NoCover k c :=
  uniform_support scale_available M

theorem two_factor_cost : ∃ C : ℕ, ∀ {D b c j k : ℕ},
    AgreeOff D (quad b c j) (quad b c k) → 0<D → 0<b → b≤c → j<k → k≤3 → c≤C*D^20 := by
  obtain ⟨T,h⟩ := cross_available
  exact ⟨separationCost T,fun e => e.pair_bound h⟩

#print axioms finite_exceptions
#print axioms every_sampling_prime
#print axioms bounded_witnesses
#print axioms robust_support
#print axioms two_factor_cost
end TimeLine
