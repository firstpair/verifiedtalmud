import VerifiedTalmud.Catalog
/-! 5a:12–13. The first flag marks what one learned in his teacher’s house, the second a child captured among Gentiles. Knowledge from the teacher’s house counts as prior knowledge. Abaye answers that a child taken captive among Gentiles never learned in a teacher’s house. -/
namespace Talmud.KnowledgeFromTheTeachersHouse
open Catalog

def paragraph12 : List String := ["אלא", "אמר", "אביי", "קסבר", "רבי", "ידיעת", "בית", "רבו", "שמה", "ידיעה"]
def paragraph13 : List String := ["א\"ל", "רב", "פפא", "לאביי", "אלא", "דקתני", "אין", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "מי", "איכא", "דלית", "ליה", "ידיעת", "בית", "רבו", "א\"ל", "אין", "משכחת", "לה", "בתינוק", "שנשבה", "לבין", "הנכרים:"]

def words : List String := paragraph12 ++ paragraph13
abbrev knewAtStart (studiedWithTeacher captiveChild : Bool) : Bool := studiedWithTeacher && !captiveChild

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["קסבר", "רבי", "ידיעת"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 3 = ["רב", "פפא", "לאביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 5 = ["ידיעת", "בית", "רבו", "שמה", "ידיעה"]) ∧
    (knewAtStart true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 33).take 5 = ["משכחת", "לה", "בתינוק", "שנשבה", "לבין"]) ∧
    (knewAtStart t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.KnowledgeFromTheTeachersHouse
