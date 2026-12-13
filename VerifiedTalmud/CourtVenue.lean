import VerifiedTalmud.Catalog

namespace Talmud.CourtVenue
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 8:6:12.
MODELING: Hisda’s challenge compares the proposed court-only bar on the heir with venue-neutral treatment of the otherwise identical impaired document. -/

def reported (court : Prop) (collect : Prop) := collect ↔ ¬court

def neutral (p : Person) (collect : Prop) (outsideResult : Prop) := p=«rav-chisda» ∧ (collect ↔ outsideResult)

theorem venueTension (court : Prop) (collect : Prop) (outsideResult : Prop) : outsideResult → neutral «rav-chisda» collect outsideResult → reported court collect → ¬court := by
  unfold reported neutral at *
  grind

theorem whatChanges (court : Prop) (collect : Prop) (outsideResult : Prop) : court → reported court collect → (neutral «rav-chisda» collect outsideResult ↔ ¬outsideResult) := by
  unfold reported neutral at *
  grind

end Talmud.CourtVenue
