import VerifiedTalmud.Catalog

namespace Talmud.SanctifiedAfterAddition
open Catalog

/- SOURCE: Sanhedrin 12b:12.
MODELING: Model only the acts already performed on day thirty, not the prospective permission. Record Rava's cancellation and Rav Nahman's simultaneous validity. -/

def voided (p : Person) (intercalated : Prop) := p=rava ∧ ¬intercalated

def stands (p : Person) (intercalated : Prop) (sanctified : Prop) := p=«rav-nachman-b-yaakov» ∧ intercalated ∧ sanctified

theorem ifSanctificationStands (intercalated : Prop) (sanctified : Prop) : sanctified → (voided rava intercalated ↔ ¬stands «rav-nachman-b-yaakov» intercalated sanctified) := by
  unfold voided stands at *
  grind

theorem noCommonFailureExceptOne (intercalated : Prop) (sanctified : Prop) : ¬voided rava intercalated ∧ ¬stands «rav-nachman-b-yaakov» intercalated sanctified ↔ intercalated ∧ ¬sanctified := by
  unfold voided stands at *
  grind

end Talmud.SanctifiedAfterAddition
