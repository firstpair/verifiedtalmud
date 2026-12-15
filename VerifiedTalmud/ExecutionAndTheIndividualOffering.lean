import VerifiedTalmud.Catalog
/-! 36a:1–2. The first flag marks that an individual’s offering overrides a Festival, the second that an execution overrides a Festival. Since an individual’s offering overrides a Festival and execution does not, execution should not override the individual’s offering. The flags are as above. For one who says vow and gift offerings are not brought on a Festival, the individual’s offering does not override it and there is no inference; the paragraph names no one. -/
namespace Talmud.ExecutionAndTheIndividualOffering
open Catalog

def paragraph1 : List String := ["מה", "יום", "טוב", "שנדחה", "מפני", "קרבן", "יחיד", "אין", "רציחה", "דוחה", "אותו", "קרבן", "יחיד", "שהוא", "דוחה", "את", "יום", "טוב", "אינו", "דין", "שלא", "תהא", "רציחה", "דוחה", "אותו"]
def paragraph2 : List String := ["הניחא", "למאן", "דאמר", "אין", "נדרים", "ונדבות", "קריבין", "ביום", "טוב", "אלא", "למאן", "דאמר", "נדרים", "ונדבות", "קריבין", "ביום", "טוב", "מאי", "איכא", "למימר"]

def words : List String := paragraph1 ++ paragraph2
abbrev inferenceHolds (offeringOverridesFestival executionOverridesFestival : Bool) : Bool := offeringOverridesFestival && !executionOverridesFestival

theorem textualCase (e : Bool) :
    ((words.drop 11).take 14 = ["קרבן", "יחיד", "שהוא", "דוחה", "את", "יום", "טוב", "אינו", "דין", "שלא", "תהא", "רציחה", "דוחה", "אותו"]) ∧
    (inferenceHolds true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 25).take 9 = ["הניחא", "למאן", "דאמר", "אין", "נדרים", "ונדבות", "קריבין", "ביום", "טוב"]) ∧
    (inferenceHolds false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExecutionAndTheIndividualOffering
