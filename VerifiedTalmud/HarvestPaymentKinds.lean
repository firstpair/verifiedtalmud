import VerifiedTalmud.Catalog

namespace Talmud.HarvestPaymentKinds
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:1:7.
MODELING: Compare full tithing only, distinguishing it from separating heave. In the first reading attributed to Rabban Shimon ben Gamliel, either single mismatch requires tithing. Hiyya's teaching requires it for a different field regardless of kind. Leave double mismatch open on the first reading and do not resolve differing local customs. -/

def first (p : Person) (sameField : Prop) (sameKind : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ((sameField ∧ ¬sameKind) ∨ (¬sameField ∧ sameKind))

def second (sameField : Prop) := ¬sameField

theorem narrowDisagreement (sameField : Prop) (sameKind : Prop) : (sameField ∨ sameKind) → (¬(first «rabban-shimon-b-gamliel-(ii)» sameField sameKind ↔ second sameField) ↔ sameField ∧ ¬sameKind) := by
  unfold first second at *
  grind

theorem evidenceFromAgreement (sameField : Prop) (sameKind : Prop) : (sameField ∨ sameKind) → ((first «rabban-shimon-b-gamliel-(ii)» sameField sameKind ∧ second sameField ↔ ¬sameField) ∧ (¬first «rabban-shimon-b-gamliel-(ii)» sameField sameKind ∧ ¬second sameField ↔ sameField ∧ sameKind)) := by
  unfold first second at *
  grind

end Talmud.HarvestPaymentKinds
