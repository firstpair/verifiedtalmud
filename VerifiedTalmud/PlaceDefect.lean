import VerifiedTalmud.Catalog

namespace Talmud.PlaceDefect
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:8:3.
MODELING: Compare Yose’s location reasoning with Yose ben Abun’s resistance to extending a rabbinic designation. Outside denotes the treatment assigned. -/

def placeRule (location : Prop) (outside : Prop) := location → outside

def limited (p : Person) (decree : Prop) (outside : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (decree → ¬outside)

theorem collision (location : Prop) (decree : Prop) (outside : Prop) : decree → location → ¬(placeRule location outside ∧ limited «rebbi-yose-b-rebbu-abun» decree outside) := by
  unfold placeRule limited at *
  grind

theorem roomForAgreement (location : Prop) (decree : Prop) (outside : Prop) : decree → (placeRule location outside ∧ limited «rebbi-yose-b-rebbu-abun» decree outside ↔ ¬location ∧ ¬outside) := by
  unfold placeRule limited at *
  grind

end Talmud.PlaceDefect
