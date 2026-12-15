import VerifiedTalmud.Catalog
/-! 29a:11–12. The first flag marks a piggul offering, the second an offering brought after the vow was delayed. Ben Azzai learns from “it” that the piggul offering is not accepted, but the offering of one who delayed his vow is. The first flag marks improper intention, the second actual eating on the third day. Aḥerim learn that the offering is disqualified by intention and not by eating on the third day. -/
namespace Talmud.BenAzzaiOnItAndTheLateVow
open Catalog

def paragraph11 : List String := ["בן", "עזאי", "אומר", "אותו", "מה", "ת\"ל", "לפי", "שנא'", "(דברים", "כג,", "כב)", "לא", "תאחר", "לשלמו", "יכול", "אף", "מאחר", "נדרו", "בלא", "ירצה", "ת\"ל", "אותו", "אותו", "בלא", "ירצה", "ואין", "המאחר", "נדרו", "בלא", "ירצה"]
def paragraph12 : List String := ["אחרים", "אומרים", "לא", "יחשב", "במחשבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי"]

def words : List String := paragraph11 ++ paragraph12
abbrev notAccepted (piggul lateVow : Bool) : Bool := piggul
abbrev disqualifiedBy (intention eatingOnThird : Bool) : Bool := intention

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 22).take 8 = ["אותו", "בלא", "ירצה", "ואין", "המאחר", "נדרו", "בלא", "ירצה"]) ∧
    (notAccepted true l = true ∧ notAccepted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (i : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 34).take 6 = ["במחשבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי"]) ∧
    (disqualifiedBy i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BenAzzaiOnItAndTheLateVow
