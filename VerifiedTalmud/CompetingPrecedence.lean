import VerifiedTalmud.Catalog

namespace Talmud.CompetingPrecedence
open Catalog

/- SOURCE: Horayot 13a:19–21.
MODELING: For equal wisdom, Shimon bar Yohai contrasts a proposed upbringing-based priority with the stated superseding category. The flags track arguments in the text, not personal worth. -/

def primaFacie (p : Person) (education : Prop) := p=«shimon-bar-yochai» ∧ education

def survives (p : Person) (education : Prop) (override : Prop) := p=«shimon-bar-yochai» ∧ education ∧ ¬override

theorem reversalCondition (education : Prop) (override : Prop) : primaFacie «shimon-bar-yochai» education ∧ ¬survives «shimon-bar-yochai» education override ↔ education ∧ override := by
  unfold primaFacie survives at *
  grind

theorem effectOfRemovingPremise (education : Prop) : survives «shimon-bar-yochai» education False ↔ primaFacie «shimon-bar-yochai» education := by
  unfold primaFacie survives at *
  grind

end Talmud.CompetingPrecedence
