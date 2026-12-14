import VerifiedTalmud.Catalog

namespace Talmud.MissedInvitation
open Catalog

/- SOURCE: Berakhot 45b:18–19.
MODELING: In the group including Mar bar Rav Ashi, distinguish personal blessing from zimmun. Assume the individual blessing is valid and only a timely invitation fulfills the additional obligation. Late attempts do not change it. -/

def caseRule (p : Person) (blessed : Prop) (invited : Prop) (complete : Prop) := p=«mar-b-rav-ashi» ∧ blessed ∧ (complete ↔ invited)

def lateRule (invited : Prop) (lateAttempt : Prop) (complete : Prop) := complete ↔ invited ∨ lateAttempt

theorem exactDivergence (blessed : Prop) (invited : Prop) (lateAttempt : Prop) (complete : Prop) : caseRule «mar-b-rav-ashi» blessed invited complete → (¬lateRule invited lateAttempt complete ↔ ¬invited ∧ lateAttempt) := by
  unfold caseRule lateRule at *
  grind

theorem separateDuties (blessed : Prop) (invited : Prop) (complete : Prop) : caseRule «mar-b-rav-ashi» blessed invited complete → ¬complete → blessed ∧ ¬invited := by
  unfold caseRule at *
  grind

end Talmud.MissedInvitation
