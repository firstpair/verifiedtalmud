import VerifiedTalmud.Catalog
/-! 89b:13–14. The availability of responders is decisive even in the absence of help from the family. Assume the relatives decline because they do not inherit, as the passage proposes. The classification then turns on whether anyone else answers. -/
namespace Talmud.RelativesWhoWillNotAnswerTheCall
open Catalog

def paragraph13 : List String := ["ומיטמא", "לה", "והא", "הכא", "דמדאורייתא", "אביה", "מיטמא", "לה", "ומדרבנן", "מיטמא", "לה", "בעל", "משום", "דהויא", "לה", "מת", "מצוה"]
def paragraph14 : List String := ["ומי", "הוי", "מת", "מצוה", "והתניא", "אי", "זהו", "מת", "מצוה", "כל", "שאין", "לו", "קוברין", "קורא", "ואחרים", "עונין", "אותו", "אין", "זה", "מת", "מצוה", "הכא", "נמי", "כיון", "דלא", "ירתי", "לה", "קריא", "ולא", "ענו", "לה"]

def words : List String := paragraph13 ++ paragraph14
abbrev unattended139 (kinRespond othersRespond : Bool) := !(kinRespond || othersRespond)

theorem textualCase (k : Bool) :
    ((words.drop 12).take 5 = ["משום", "דהויא", "לה", "מת", "מצוה"] ∧
     (words.drop 30).take 8 = ["קורא", "ואחרים", "עונין", "אותו", "אין", "זה", "מת", "מצוה"]) ∧
    (unattended139 k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o : Bool) :
    ((words.drop 40).take 8 = ["כיון", "דלא", "ירתי", "לה", "קריא", "ולא", "ענו", "לה"]) ∧
    (unattended139 false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RelativesWhoWillNotAnswerTheCall
