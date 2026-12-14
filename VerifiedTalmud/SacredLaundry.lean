import VerifiedTalmud.Catalog

namespace Talmud.SacredLaundry
open Catalog

/- SOURCE: Zevachim 93b:17–18.
MODELING: Compare the explicit garment term with the extension to the named materials. Apply the place requirement uniformly. -/

def required (cloth : Prop) (sack : Prop) (hide : Prop) := cloth ∨ sack ∨ hide

def compliant (cloth : Prop) (sack : Prop) (hide : Prop) (sacred : Prop) := (cloth ∨ sack ∨ hide) → sacred

theorem additionalCoverage (cloth : Prop) (sack : Prop) (hide : Prop) : required cloth sack hide ∧ ¬cloth ↔ ¬cloth ∧ (sack ∨ hide) := by
  unfold required at *
  grind

theorem separatingPlaceViolations (cloth : Prop) (sack : Prop) (hide : Prop) (sacred : Prop) : (cloth → sacred) ∧ ¬compliant cloth sack hide sacred ↔ ¬cloth ∧ (sack ∨ hide) ∧ ¬sacred := by
  unfold compliant at *
  grind

end Talmud.SacredLaundry
