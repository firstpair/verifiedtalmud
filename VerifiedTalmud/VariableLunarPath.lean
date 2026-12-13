import VerifiedTalmud.Catalog

namespace Talmud.VariableLunarPath
open Catalog

/- SOURCE: Rosh Hashanah 25a:7–8.
MODELING: Represent Gamliel's tradition by two distinct ordered possibilities for lunar travel. No astronomical estimates or fixed numerical periods are inferred. -/

def paths (p : Person) (shortPath : Nat) (longPath : Nat) (observed : Nat) := p=«rabban-gamliel» ∧ shortPath<longPath ∧ (observed=shortPath ∨ observed=longPath)

theorem failureOfUniformTiming (shortPath : Nat) (longPath : Nat) (observed : Nat) : paths «rabban-gamliel» shortPath longPath observed → ∀ k : Nat, k≠shortPath ∨ k≠longPath := by
  unfold paths at *
  grind

theorem secondPossibilitySurvives (shortPath : Nat) (longPath : Nat) (observed : Nat) : paths «rabban-gamliel» shortPath longPath observed → paths «rabban-gamliel» shortPath longPath shortPath ∧ paths «rabban-gamliel» shortPath longPath longPath ∧ (observed< longPath ↔ observed=shortPath) := by
  unfold paths at *
  grind

end Talmud.VariableLunarPath
