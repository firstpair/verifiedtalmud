import VerifiedTalmud.Catalog

namespace Talmud.NazirSurplusOrder
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 2:4:5.
MODELING: Restrict final offerings to the two named and destinations to gift or well-being. Retain both reported positions. -/

def hisda (p : Person) (peaceLast : Prop) (gift : Prop) := p=«rav-chisda» ∧ (gift ↔ ¬peaceLast)

def zeira (p : Person) (gift : Prop) := p=«rav-zera» ∧ gift

theorem jointAnswer (peaceLast : Prop) (gift : Prop) : hisda «rav-chisda» peaceLast gift ∧ zeira «rav-zera» gift ↔ ¬peaceLast ∧ gift := by
  unfold hisda zeira at *
  grind

theorem diagnosticAssignment (peaceLast : Prop) (gift : Prop) : peaceLast → (hisda «rav-chisda» peaceLast gift ↔ ¬zeira «rav-zera» gift) := by
  unfold hisda zeira at *
  grind

end Talmud.NazirSurplusOrder
