import VerifiedTalmud.Catalog

namespace Talmud.TeacherQuotation
open Catalog

/- SOURCE: Pesachim 18b:11–13.
MODELING: Ashi allows Yose to state Akiva’s rule without accepting it. Model the conflict between a reported quotation and personal disagreement under a proposed endorsement convention. -/

def teacherQuotation (p : Person) (reports : Prop) (agrees : Prop) (convention : Prop) := p=«rav-ashi» ∧ ((convention → reports → agrees) ∧ ¬agrees)

theorem criterion (agrees : Prop) (convention : Prop) : teacherQuotation «rav-ashi» True agrees convention ↔ ¬agrees ∧ ¬convention := by
  unfold teacherQuotation at *
  grind

theorem consequence (agrees : Prop) : teacherQuotation «rav-ashi» True agrees False ↔ teacherQuotation «rav-ashi» False agrees False := by
  unfold teacherQuotation at *
  grind

end Talmud.TeacherQuotation
