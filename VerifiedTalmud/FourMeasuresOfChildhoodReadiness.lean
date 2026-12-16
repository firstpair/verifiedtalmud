import VerifiedTalmud.Catalog
/-! 2b:4–7. The first pair tests independence from the mother and ability to wave the lulav. Neither is used as a substitute for the other. Wrapping oneself is the criterion for fringes. Safeguarding tefillin triggers the father’s purchase. -/
namespace Talmud.FourMeasuresOfChildhoodReadiness
open Catalog

def paragraph4 : List String := ["הכל", "חייבין", "בסוכה", "לאיתויי", "מאי", "לאיתויי", "קטן", "שאינו", "צריך", "לאמו", "דתנן", "קטן", "שאינו", "צריך", "לאמו", "חייב", "בסוכה"]
def paragraph5 : List String := ["הכל", "חייבין", "בלולב", "לאיתויי", "מאי", "לאיתויי", "קטן", "היודע", "לנענע", "דתנן", "קטן", "היודע", "לנענע", "חייב", "בלולב"]
def paragraph6 : List String := ["הכל", "חייבין", "בציצית", "לאיתויי", "מאי", "לאיתויי", "קטן", "היודע", "להתעטף", "דתניא", "קטן", "היודע", "להתעטף", "חייב", "בציצית"]
def paragraph7 : List String := ["הכל", "חייבין", "בתפילין", "לאיתויי", "מאי", "לאיתויי", "קטן", "היודע", "לשמור", "תפלין", "דתניא", "קטן", "היודע", "לשמור", "תפלין", "אביו", "לוקח", "לו", "תפלין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev duties295 (independent wave wrap guard : Bool) := ((independent,wave),(wrap,guard))

theorem textualCase (i w a b : Bool) :
    ((words.drop 11).take 6 = ["קטן", "שאינו", "צריך", "לאמו", "חייב", "בסוכה"] ∧
     (words.drop 27).take 5 = ["קטן", "היודע", "לנענע", "חייב", "בלולב"]) ∧
    ((duties295 i w a b).1 = (true,false) ↔ i = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases a <;> cases b <;> decide

theorem consequence (i w a b : Bool) :
    ((words.drop 42).take 5 = ["קטן", "היודע", "להתעטף", "חייב", "בציצית"] ∧
     (words.drop 58).take 8 = ["קטן", "היודע", "לשמור", "תפלין", "אביו", "לוקח", "לו", "תפלין"]) ∧
    ((duties295 i w a b).2 = (true,true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases a <;> cases b <;> decide

end Talmud.FourMeasuresOfChildhoodReadiness
