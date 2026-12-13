import VerifiedTalmud.Catalog

namespace Talmud.PlaceOrSpecies
open Catalog

/- SOURCE: Menachot 71a:10–12.
MODELING: Place and kind respectively denote sources eligible for the omer. Contrast the adopted location test with the proposed species test for prior harvest. -/

def location (place : Prop) := ¬place

def species (kind : Prop) := ¬kind

theorem distinctPermissions (place : Prop) (kind : Prop) : location place ∧ ¬species kind ↔ ¬place ∧ kind := by
  unfold location species at *
  grind

theorem noDistinguishingCase (place : Prop) (kind : Prop) : (location place ↔ species kind) ↔ (place ↔ kind) := by
  unfold location species at *
  grind

end Talmud.PlaceOrSpecies
