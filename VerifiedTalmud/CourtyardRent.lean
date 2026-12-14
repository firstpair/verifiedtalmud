import VerifiedTalmud.Catalog

namespace Talmud.CourtyardRent
open Catalog

/- SOURCE: Bava Metzia 64b:5–6.
MODELING: Contrast the two versions of Nahman's assessment. Earlier denotes a loan already made without a lodging condition, stipulated the explicit exchange. Limit to the two grounds recounted. -/

def narrow (p : Person) (stipulated : Prop) := p=«rav-nachman-b-yaakov» ∧ stipulated

def broad (p : Person) (earlier : Prop) (stipulated : Prop) := p=«rav-nachman-b-yaakov» ∧ (earlier ∨ stipulated)

theorem whichLoanMatters (earlier : Prop) (stipulated : Prop) : ¬(narrow «rav-nachman-b-yaakov» stipulated ↔ broad «rav-nachman-b-yaakov» earlier stipulated) ↔ earlier ∧ ¬stipulated := by
  unfold narrow broad at *
  grind

theorem sensitivityToContractForm (earlier : Prop) : (¬(narrow «rav-nachman-b-yaakov» False ↔ narrow «rav-nachman-b-yaakov» True) ∧ (broad «rav-nachman-b-yaakov» earlier False ↔ broad «rav-nachman-b-yaakov» earlier True)) ↔ earlier := by
  unfold narrow broad at *
  grind

end Talmud.CourtyardRent
