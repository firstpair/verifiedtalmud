import VerifiedTalmud.Catalog

namespace Talmud.UnqualifiedAvin
open Catalog

/- SOURCE: Kiddushin 44a:15–16.
MODELING: Rav Nahman bar Yitzhak declines to expand the unqualified name Avin. Test when comparison of two opposed reports can establish a personal contradiction. Patronymic denotes a proposed matching expansion, not independent evidence. -/

def contradiction (samePerson : Prop) (opposite : Prop) := samePerson ∧ opposite

def caution (p : Person) (patronymic : Prop) := p=«rav-nahman-b-yitzhak» ∧ ¬patronymic

theorem missingPremise (samePerson : Prop) (opposite : Prop) (patronymic : Prop) : caution «rav-nahman-b-yitzhak» patronymic → opposite → (contradiction samePerson opposite ↔ samePerson) := by
  unfold contradiction caution at *
  grind

theorem twoConsistentModels (opposite : Prop) (patronymic : Prop) : caution «rav-nahman-b-yitzhak» patronymic → (¬(contradiction True opposite ↔ contradiction False opposite) ↔ opposite) := by
  unfold contradiction caution at *
  grind

end Talmud.UnqualifiedAvin
