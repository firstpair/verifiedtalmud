import VerifiedTalmud.Catalog

namespace Talmud.ConcealedPearl
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:7:3.
MODELING: Model Mattaniah’s example as a counterexample to inferring low value from small area. Assume additive values and a hypothetical target. -/

def sufficient (p : Person) (land : Nat) (pearl : Nat) (minimumValue : Nat) := p=«rebbi-mattaniah» ∧ land+pearl≥minimumValue

theorem neededValue (land : Nat) (pearl : Nat) (minimumValue : Nat) : land<minimumValue → (sufficient «rebbi-mattaniah» land pearl minimumValue ↔ pearl≥minimumValue-land) := by
  unfold sufficient at *
  grind

theorem smallestWitness (land : Nat) (minimumValue : Nat) : land<minimumValue → sufficient «rebbi-mattaniah» land (minimumValue-land) minimumValue ∧ ¬sufficient «rebbi-mattaniah» land (minimumValue-land-1) minimumValue := by
  unfold sufficient at *
  grind

end Talmud.ConcealedPearl
