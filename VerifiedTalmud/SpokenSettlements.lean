import VerifiedTalmud.Catalog

namespace Talmud.SpokenSettlements
open Catalog

/- SOURCE: Kiddushin 9b:5–6.
MODELING: Contrast enforceability by speech in Rav's settlement case with the consent rule for writing proposed in the reply. Distinguish the two questions without deciding document betrothal. -/

def settled (p : Person) (oral : Prop) (betrothed : Prop) := p=rav ∧ oral ∧ betrothed

def proper (written : Prop) (bothConsent : Prop) := written → bothConsent

theorem noWritingNeeded (oral : Prop) (betrothed : Prop) (written : Prop) (bothConsent : Prop) : settled rav oral betrothed → ¬bothConsent → (proper written bothConsent ↔ ¬written) := by
  unfold settled proper at *
  grind

theorem writingIsInsufficient (oral : Prop) (betrothed : Prop) (written : Prop) (bothConsent : Prop) : written → bothConsent → ¬betrothed → proper written bothConsent ∧ ¬settled rav oral betrothed := by
  unfold settled proper at *
  grind

end Talmud.SpokenSettlements
