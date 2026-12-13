import VerifiedTalmud.Catalog

namespace Talmud.JoinedMaterials
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:6:6.
MODELING: Test Rabbi Haggai's single wearer proposal against the final necessary condition of attachment. No converse assumed. -/

def candidate (p : Person) (samePerson : Prop) (bothMaterials : Prop) := p=«rabbi-haggai» ∧ samePerson ∧ bothMaterials

def condition (joined : Prop) (prohibited : Prop) := prohibited → joined

theorem singleWearerInsufficient (samePerson : Prop) (bothMaterials : Prop) (joined : Prop) (prohibited : Prop) : candidate «rabbi-haggai» samePerson bothMaterials → condition joined prohibited → ¬joined → ¬prohibited := by
  unfold candidate condition at *
  grind

theorem necessaryBridge (samePerson : Prop) (bothMaterials : Prop) (joined : Prop) (prohibited : Prop) : condition joined prohibited → (candidate «rabbi-haggai» samePerson bothMaterials → prohibited) → (candidate «rabbi-haggai» samePerson bothMaterials → joined) := by
  unfold candidate condition at *
  grind

end Talmud.JoinedMaterials
