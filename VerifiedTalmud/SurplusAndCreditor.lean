import VerifiedTalmud.Catalog

namespace Talmud.SurplusAndCreditor
open Catalog

/- SOURCE: Ketubot 90b:13–16.
MODELING: Compare the school's parallel treatment of creditor payment and the other contract with Rabbah's proposal that creditor payment always qualifies as surplus. Treat Yosef's challenge separately. -/

def parallel (otherContract : Prop) (creditor : Prop) := otherContract ↔ creditor

def common (p : Person) (creditor : Prop) := p=«rabbah-b-nachmani» ∧ creditor

theorem distinguishingVerdict (otherContract : Prop) (creditor : Prop) : common «rabbah-b-nachmani» creditor ∧ ¬parallel otherContract creditor ↔ creditor ∧ ¬otherContract := by
  unfold parallel common at *
  grind

theorem testingCreditorRejection (otherContract : Prop) (creditor : Prop) : ¬creditor → ¬common «rabbah-b-nachmani» creditor ∧ (parallel otherContract creditor ↔ ¬otherContract) := by
  unfold parallel common at *
  grind

end Talmud.SurplusAndCreditor
