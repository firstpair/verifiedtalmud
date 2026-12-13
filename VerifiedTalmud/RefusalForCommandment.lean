import VerifiedTalmud.Catalog

namespace Talmud.RefusalForCommandment
open Catalog

/- SOURCE: Yevamot 109a:14–17.
MODELING: Examine Bar Kappara's advice with the exception in the reply to Eliezer's case. Limit aversion to a requirement to avoid encouragement in the modeled case. -/

def general (p : Person) (aversion : Prop) := p=«bar-kappara» ∧ aversion

def qualified (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) := aversion ∧ ¬mitzvah → ¬encouraged

def caseRule (p : Person) (encouraged : Prop) := p=Person.eliezer ∧ encouraged

theorem exceptionNeeded (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) : general «bar-kappara» aversion → qualified mitzvah encouraged aversion → caseRule Person.eliezer encouraged → mitzvah := by
  unfold general qualified caseRule at *
  grind

theorem unqualifiedClash (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) : general «bar-kappara» aversion → caseRule Person.eliezer encouraged → mitzvah → qualified mitzvah encouraged aversion ∧ ¬(aversion → ¬encouraged) := by
  unfold general qualified caseRule at *
  grind

end Talmud.RefusalForCommandment
