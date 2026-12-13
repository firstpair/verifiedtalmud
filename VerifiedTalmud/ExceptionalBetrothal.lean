import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalBetrothal
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:15.
MODELING: Test Yehuda's concession of effective betrothal for the disputed case even on a restrictive reading. Otherwise denotes permission. -/

def concession (p : Person) (disputed : Prop) (valid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (disputed → valid)

def collapse (valid : Prop) (otherwise : Prop) := valid → otherwise

theorem validityWithoutPermission (disputed : Prop) (valid : Prop) (otherwise : Prop) : concession «rabbi-yehudah-b-ilai» disputed valid → disputed → ¬otherwise → ¬collapse valid otherwise := by
  unfold concession collapse at *
  grind

theorem effectOfAssumingTheCollapse (disputed : Prop) (valid : Prop) (otherwise : Prop) : concession «rabbi-yehudah-b-ilai» disputed valid → disputed → ¬otherwise → ∀ g : Prop, ((valid ∧ g → otherwise) ↔ ¬g) := by
  unfold concession at *
  grind

end Talmud.ExceptionalBetrothal
