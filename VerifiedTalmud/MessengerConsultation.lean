import VerifiedTalmud.Catalog

namespace Talmud.MessengerConsultation
open Catalog

/- SOURCE: Nedarim 54a:6–7.
MODELING: Ḥisda’s objection uses the premise that category membership from consultation would shift liability to the principal. Abaye allows Akiva’s reading, so keep that bridge conditional. -/

def messengerConsultation (p : Person) (category : Prop) (bridge : Prop) (agent : Prop) := p=«rav-chisda» ∧ (category → bridge → ¬agent)

theorem criterion (bridge : Prop) : messengerConsultation «rav-chisda» True bridge True ↔ ¬bridge := by
  unfold messengerConsultation at *
  grind

theorem consequence (category : Prop) (bridge : Prop) : messengerConsultation «rav-chisda» category bridge True ↔ ¬category ∨ ¬bridge := by
  unfold messengerConsultation at *
  grind

end Talmud.MessengerConsultation
