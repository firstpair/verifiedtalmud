import VerifiedTalmud.Catalog

namespace Talmud.AbsentDebtor
open Catalog

/- SOURCE: Arakhin 22b:9.
MODELING: Compare creditor and marriage-contract cases in the debtor’s absence. Hold the relevant oath or proof requirements fixed. -/

def narrow (p : Person) (marriage : Prop) := p=«rabbi-yitzhak-nappaha» ∧ marriage

def broad (p : Person) (marriage : Prop) (creditor : Prop) := p=«rav-nachman-b-yaakov» ∧ (marriage ∨ creditor)

theorem addedCases (marriage : Prop) (creditor : Prop) : broad «rav-nachman-b-yaakov» marriage creditor ∧ ¬narrow «rabbi-yitzhak-nappaha» marriage ↔ creditor ∧ ¬marriage := by
  unfold narrow broad at *
  grind

theorem commonEntitlement (marriage : Prop) (creditor : Prop) : marriage → (narrow «rabbi-yitzhak-nappaha» marriage ↔ broad «rav-nachman-b-yaakov» marriage creditor) ∧ broad «rav-nachman-b-yaakov» marriage creditor := by
  unfold narrow broad at *
  grind

end Talmud.AbsentDebtor
