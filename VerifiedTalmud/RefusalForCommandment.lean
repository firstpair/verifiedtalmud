import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RefusalForCommandment
open Catalog

/- SOURCE: Yevamot 109a:14–17.
MODELING: Examine Bar Kappara's advice with the exception in the reply to Eliezer's case. Limit aversion to a requirement to avoid encouragement in the modeled case. -/

def general (p : Person) (aversion : Prop) := p=«bar-kappara» ∧ aversion

def qualified (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) := aversion ∧ ¬mitzvah → ¬encouraged

def caseRule (p : Person) (encouraged : Prop) := p=Person.eliezer ∧ encouraged

def attribution15 : List String := ["רבן", "גמליאל", "אומר", "אם", "מיאנה", "מיאנה", "ואם", "לאו", "תמתין", "עד", "שתגדיל", "ותצא", "הלזו", "משום", "אחות", "אשה"]
def attribution16 : List String := ["רבי", "יהושע", "אומר", "אי", "לו", "על", "אשתו", "אי", "לו", "על", "אשת", "אחיו", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "בחליצה:"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution15.drop 0).take 3 = ["רבן", "גמליאל", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution16.drop 0).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem exceptionNeeded (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) : (participant «rabban-gamliel» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (general «bar-kappara» aversion → qualified mitzvah encouraged aversion → caseRule Person.eliezer encouraged → mitzvah) := by
  refine ⟨by decide, ?_⟩
  unfold general qualified caseRule at *
  grind

theorem unqualifiedClash (mitzvah : Prop) (encouraged : Prop) (aversion : Prop) : (participant «rabban-gamliel» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (general «bar-kappara» aversion → caseRule Person.eliezer encouraged → mitzvah → qualified mitzvah encouraged aversion ∧ ¬(aversion → ¬encouraged)) := by
  refine ⟨by decide, ?_⟩
  unfold general qualified caseRule at *
  grind

end Talmud.RefusalForCommandment
