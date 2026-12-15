import VerifiedTalmud.Catalog
/-! 28b:10–11. He cites the baraita that a priest may not add a blessing of his own, though the time of blessing has passed once he has blessed. The flags mark an addition and that it is made within the blessing; such an addition violates “do not add”. The baraita speaks of a priest who had not finished the fixed blessing and added in its midst; that is the violation, so it says nothing about an addition after the time has passed. -/
namespace Talmud.NoAddedPriestlyBlessing
open Catalog

def paragraph10 : List String := ["מתיב", "רב", "שמן", "בר", "אבא", "מנין", "לכהן", "שעולה", "לדוכן", "שלא", "יאמר", "הואיל", "ונתנה", "לי", "תורה", "רשות", "לברך", "את", "ישראל", "אוסיף", "ברכה", "אחת", "משלי", "כגון", "(דברים", "א,", "יא)", "ה'", "אלהי", "אבותיכם", "יוסף", "עליכם", "ת\"ל", "(דברים", "ד,", "ב)", "לא", "תוסיפו", "על", "הדבר", "והא", "הכא", "כיון", "דבריך", "ליה", "עברה", "ליה", "זמניה", "וקתני", "דעבר"]
def paragraph11 : List String := ["הכא", "במאי", "עסקינן", "בדלא", "סיים"]

def words : List String := paragraph10 ++ paragraph11
abbrev violates (added midBlessing : Bool) : Bool := added && midBlessing
abbrev objector : Person := «rav-shemen-bar-abba»

def inPassage (p : Person) : Bool :=
  if p = «rav-shemen-bar-abba» then decide ((words.drop 1).take 4 = ["רב", "שמן", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 36).take 4 = ["לא", "תוסיפו", "על", "הדבר"]) ∧
    (objector = «rav-shemen-bar-abba» ∧ violates true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 50).take 5 = ["הכא", "במאי", "עסקינן", "בדלא", "סיים"]) ∧
    (violates a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoAddedPriestlyBlessing
