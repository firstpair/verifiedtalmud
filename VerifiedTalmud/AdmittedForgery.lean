import VerifiedTalmud.Catalog

namespace Talmud.AdmittedForgery
open Catalog

/- SOURCE: Bava Batra 32b:1–4.
MODELING: Compare Rabba’s alternative plea with Rav Yosef’s evidentiary objection after admitted forgery. Any independent sufficient proof would bypass the dispute. Paragraph three has רבה in Hebrew. -/

def plea (p : Person) (credibleAlternative : Prop) (independent : Prop) := p=«rabbah-b-nachmani» ∧ (independent ∨ credibleAlternative)

def proof (p : Person) (independent : Prop) := p=«rav-yosef-b-chiyya» ∧ independent

theorem disputedReliance (credibleAlternative : Prop) (independent : Prop) : plea «rabbah-b-nachmani» credibleAlternative independent ∧ ¬proof «rav-yosef-b-chiyya» independent ↔ credibleAlternative ∧ ¬independent := by
  unfold plea proof at *
  grind

theorem agreementTest (credibleAlternative : Prop) (independent : Prop) : (plea «rabbah-b-nachmani» credibleAlternative independent ↔ proof «rav-yosef-b-chiyya» independent) ↔ (credibleAlternative → independent) := by
  unfold plea proof at *
  grind

end Talmud.AdmittedForgery
