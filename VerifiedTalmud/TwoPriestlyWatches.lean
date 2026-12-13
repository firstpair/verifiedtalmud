import VerifiedTalmud.Catalog

namespace Talmud.TwoPriestlyWatches
open Catalog

/- SOURCE: Yevamot 100b:4–5.
MODELING: Count distinct watches served and shares received by the son of two possible priestly fathers. Serving in both watches means two appearances only if the watches are distinct. -/

def allocation (firstWatch : Nat) (secondWatch : Nat) (shares : Nat) := (firstWatch=secondWatch ∧ shares=1) ∨ (firstWatch≠secondWatch ∧ shares=0)

def duty (firstWatch : Nat) (secondWatch : Nat) (services : Nat) := (firstWatch=secondWatch ∧ services=1) ∨ (firstWatch≠secondWatch ∧ services=2)

theorem combinedInvariant (firstWatch : Nat) (secondWatch : Nat) (shares : Nat) (services : Nat) : allocation firstWatch secondWatch shares → duty firstWatch secondWatch services → services+shares=2 := by
  unfold allocation duty at *
  grind

theorem extraObligationWithoutAShare (firstWatch : Nat) (secondWatch : Nat) (shares : Nat) (services : Nat) : allocation firstWatch secondWatch shares → duty firstWatch secondWatch services → (shares<services ↔ firstWatch≠secondWatch ∧ services-shares=2) := by
  unfold allocation duty at *
  grind

end Talmud.TwoPriestlyWatches
