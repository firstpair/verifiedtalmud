import VerifiedTalmud.Catalog
/-! 80b:9–11. The first flag records that the new food is of a different kind, the second that the old food was finished. Only a different kind requires telling them. In the first answer the mishna speaks of one kind and “diminished” means crumbled away entirely. -/
namespace Talmud.AddingToTheAlleyMerger
open Catalog

def paragraph9 : List String := ["גמ׳", "במאי", "עסקינן", "אילימא", "במין", "אחד", "מאי", "איריא", "נתמעט", "אפילו", "כלה", "נמי"]
def paragraph10 : List String := ["אלא", "בשני", "מינין", "אפילו", "נתמעט", "נמי", "לא", "דתניא", "כלה", "האוכל", "ממין", "אחד", "אין", "צריך", "להודיע", "מב'", "מינים", "צריך", "להודיע"]
def paragraph11 : List String := ["איבעית", "אימא", "ממין", "אחד", "ואיבעית", "אימא", "משני", "מינין", "איבעית", "אימא", "ממין", "אחד", "מאי", "נתמעט", "נתמטמט"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mustInform (twoKinds finished : Bool) := twoKinds && finished
abbrev readAsCrumbled (oneKind firstAnswer : Bool) := oneKind && firstAnswer

theorem textualCase (k : Bool) :
    ((words.drop 20).take 7 = ["כלה", "האוכל", "ממין", "אחד", "אין", "צריך", "להודיע"]) ∧
    (mustInform k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k a : Bool) :
    ((words.drop 43).take 3 = ["מאי", "נתמעט", "נתמטמט"]) ∧
    (readAsCrumbled k a = true ↔ k = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases a <;> decide

end Talmud.AddingToTheAlleyMerger
