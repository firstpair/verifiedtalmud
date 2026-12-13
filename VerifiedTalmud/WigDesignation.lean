import VerifiedTalmud.Catalog

namespace Talmud.WigDesignation
open Catalog

/- SOURCE: Arakhin 7b:5.
MODELING: Restrict to Rav's wig interpretation. Giving instructions separate the item from the body. Test benefit only on this ground, leaving natural hair outside the inference. -/

def designation (p : Person) (wig : Prop) (gift : Prop) (body : Prop) := p=rav ∧ wig ∧ (body ↔ ¬gift)

def permitted (body : Prop) (benefit : Prop) := benefit ↔ ¬body

theorem decisiveInstruction (wig : Prop) (gift : Prop) (body : Prop) (benefit : Prop) : designation rav wig gift body → permitted body benefit → (benefit ↔ gift) := by
  unfold designation permitted at *
  grind

theorem oppositeDirections (g : Prop) (b c x y : Prop) : designation rav True g b → designation rav True (¬g) c → permitted b x → permitted c y → ¬(b ↔ c) ∧ ¬(x ↔ y) := by
  unfold designation permitted at *
  grind

end Talmud.WigDesignation
