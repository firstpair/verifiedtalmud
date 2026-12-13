import VerifiedTalmud.Catalog

namespace Talmud.NearbyFlutes
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 23:4:1.
MODELING: Keep the flutes’ nearby provenance test separate from the intended-beneficiary test for the other arrangements. Neither is made a universal rule. -/

def nearbyFlutes (near : Prop) (designated : Prop) := near ∧ ¬designated

theorem criterion (near : Prop) : nearbyFlutes near False ↔ near := by
  unfold nearbyFlutes at *
  grind

theorem consequence : ¬nearbyFlutes False False ∧ ¬nearbyFlutes True True ∧ nearbyFlutes True False := by
  unfold nearbyFlutes at *
  grind

end Talmud.NearbyFlutes
