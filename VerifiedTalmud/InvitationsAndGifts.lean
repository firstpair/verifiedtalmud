import VerifiedTalmud.Catalog

namespace Talmud.InvitationsAndGifts
open Catalog

/- SOURCE: Chullin 44b:12.
MODELING: Study each response policy for a sent gift or an invitation from the Nasi's house. Stop before the explanation of Zeira's conduct. -/

def elazar (p : Person) (gift : Prop) (invitation : Prop) (taken : Prop) := p=«rabbi-elazar-b-pedat» ∧ (gift ∨ invitation → ¬taken)

def zeira (p : Person) (gift : Prop) (invitation : Prop) (taken : Prop) := p=«rav-zera» ∧ (gift → ¬taken) ∧ (invitation → taken)

theorem resolvingAttribution (gift : Prop) (invitation : Prop) (taken : Prop) : invitation → ¬(elazar «rabbi-elazar-b-pedat» gift invitation taken ∧ zeira «rav-zera» gift invitation taken) := by
  unfold elazar zeira at *
  grind

theorem observationalEquivalence (gift : Prop) (invitation : Prop) (taken : Prop) : ¬invitation → (elazar «rabbi-elazar-b-pedat» gift invitation taken ↔ zeira «rav-zera» gift invitation taken) := by
  unfold elazar zeira at *
  grind

end Talmud.InvitationsAndGifts
