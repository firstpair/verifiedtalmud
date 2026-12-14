import VerifiedTalmud.Catalog

namespace Talmud.FallbackCloth
open Catalog

/- SOURCE: Shabbat 134a:12.
MODELING: Model only the material availability assumed by Abaye's alternative in the absence of the usual pouch. This is not medical guidance. -/

def route (p : Person) (pouch : Prop) (cloth : Prop) (substitute : Prop) := p=abaye ∧ (substitute ↔ ¬pouch ∧ cloth)

theorem resourceTest (pouch : Prop) (cloth : Prop) (substitute : Prop) : route abaye pouch cloth substitute → (pouch ∨ substitute ↔ pouch ∨ cloth) := by
  unfold route at *
  grind

theorem lossOfTheFallback (pouch : Prop) (cloth : Prop) (substitute : Prop) : route abaye pouch cloth substitute → ¬pouch → (¬substitute ↔ ¬cloth) := by
  unfold route at *
  grind

end Talmud.FallbackCloth
