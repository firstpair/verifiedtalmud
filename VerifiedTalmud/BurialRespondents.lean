import VerifiedTalmud.Catalog

namespace Talmud.BurialRespondents
open Catalog

/- SOURCE: Nazir 43b:1–3.
MODELING: For the priest’s father compare Rav’s ordinary kinship ground with Hisda’s added ground of an unattended burial. Treat the isolated road as lack of available responders. Model grounds to proceed, leaving duty and permission distinct. -/

def ordinary (p : Person) (whole : Prop) := p=rav ∧ whole

def combined (p : Person) (whole : Prop) (answers : Prop) := p=«rav-chisda» ∧ (whole ∨ ¬answers)

theorem additionalGround (whole : Prop) (answers : Prop) : combined «rav-chisda» whole answers ∧ ¬ordinary rav whole ↔ ¬whole ∧ ¬answers := by
  unfold ordinary combined at *
  grind

theorem whenResponseMatters (whole : Prop) (answers : Prop) : ¬(combined «rav-chisda» whole answers ↔ combined «rav-chisda» whole (¬answers)) ↔ ¬whole := by
  unfold combined at *
  grind

end Talmud.BurialRespondents
