import VerifiedTalmud.Catalog
/-! 23a:13–14. The first flag marks that his son had died, the second that the knife touched him. While the son still convulsed he was alive, so the knife was not impure. The Tosefta cites the verse about Manasseh, king of Judah, who shed innocent blood. The first flag marks that the bloodshed came first, the second that the lottery was instituted only after the broken leg. Both together are implausible: no lottery for a killing, yet one for a broken leg. -/
namespace Talmud.WhichIncidentCameFirst
open Catalog

def paragraph13 : List String := ["בא", "אביו", "של", "תינוק", "ומצאו", "כשהוא", "מפרפר", "אמר", "הרי", "הוא", "כפרתכם", "ועדיין", "בני", "מפרפר", "ולא", "נטמאה", "סכין", "ללמדך", "שקשה", "עליהם", "טהרת", "כלים", "יותר", "משפיכות", "דמים", "וכן", "הוא", "אומר", "(מלכים", "ב", "כא,", "טז)", "וגם", "דם", "נקי", "שפך", "מנשה", "[הרבה", "מאד]", "עד", "אשר", "מלא", "ירושלים", "פה", "לפה"]
def paragraph14 : List String := ["הי", "מעשה", "קדים", "אילימא", "דשפיכות", "דמים", "השתא", "אשפיכות", "דמים", "לא", "תקינו", "פייסא", "אנשברה", "רגלו", "תקינו", "אלא", "דנשברה", "רגלו", "קדים"]

def words : List String := paragraph13 ++ paragraph14
abbrev knifeImpure (sonDead touched : Bool) : Bool := sonDead && touched
abbrev plausibleOrder (bloodshedFirst lotteryOnlyAfterLeg : Bool) : Bool := !(bloodshedFirst && lotteryOnlyAfterLeg)

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 36).take 1 = ["מנשה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 11).take 6 = ["ועדיין", "בני", "מפרפר", "ולא", "נטמאה", "סכין"]) ∧
    (knifeImpure false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 51).take 9 = ["השתא", "אשפיכות", "דמים", "לא", "תקינו", "פייסא", "אנשברה", "רגלו", "תקינו"]) ∧
    (plausibleOrder b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhichIncidentCameFirst
