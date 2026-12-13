import VerifiedTalmud.Catalog

namespace Talmud.ThreeMetalOrdering
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 4:1:1.
MODELING: Represent direction of acquisition as increasing rank. Test whether the two stated metal comparisons are compatible with this extra hypothesis. It supplies a conditional implication for an unstated pair. -/

def ordered (bronze : Nat) (silver : Nat) (gold : Nat) := bronze<silver ∧ silver<gold

theorem unlistedPair (bronze : Nat) (silver : Nat) (gold : Nat) : ordered bronze silver gold → bronze+2≤gold ∧ ¬gold<bronze := by
  unfold ordered at *
  grind

theorem minimalRepresentation (bronze : Nat) (silver : Nat) (gold : Nat) : ordered bronze silver gold → gold=bronze+2 → silver=bronze+1 ∧ silver+1=gold := by
  unfold ordered at *
  grind

end Talmud.ThreeMetalOrdering
