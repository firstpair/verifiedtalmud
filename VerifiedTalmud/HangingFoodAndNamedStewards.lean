import VerifiedTalmud.Catalog
/-! 111b:12–13. Classify the foods mentioned in the proverb without asserting a causal relation. Use the two names as literary designations. Naval here is the steward of poverty, distinct from the biblical person. -/
namespace Talmud.HangingFoodAndNamedStewards
open Catalog

def paragraph12 : List String := ["תלאי", "בביתא", "קשי", "לעניותא", "כדאמרי", "אינשי", "תלא", "סילתא", "תלא", "מזוניה", "ולא", "אמרן", "אלא", "ריפתא", "אבל", "בישרא", "וכוורי", "לית", "לן", "בה", "אורחיה", "היא", "פארי", "בביתא", "קשי", "לעניותא", "נשורא", "בביתא", "קשי", "לעניותא", "בלילי", "שבתות", "ובלילי", "רביעית", "שרו", "מזיקין", "עילויה"]
def paragraph13 : List String := ["איסרא", "דמזוני", "נקיד", "שמיה", "איסרא", "דעניותא", "נבל", "שמיה", "צעא", "אפומא", "דחצבא", "קשי", "לעניותא", "מאן", "דשתי", "מיא", "בצעי", "קשי", "לברוקתי", "דאכיל", "תחלי", "ולא", "משי", "ידיה", "מפחיד", "תלתין", "יומין"]

def words : List String := paragraph12 ++ paragraph13
inductive Food where | bread | meat | fish deriving DecidableEq
open Food
abbrev mentioned (f : Food) := f == bread
abbrev steward (poverty : Bool) := if poverty then "נבל" else "נקיד"

theorem textualCase  :
    ((words.drop 0).take 4 = ["תלאי", "בביתא", "קשי", "לעניותא"] ∧
     (words.drop 10).take 10 = ["ולא", "אמרן", "אלא", "ריפתא", "אבל", "בישרא", "וכוורי", "לית", "לן", "בה"]) ∧
    (mentioned bread = true ∧ mentioned meat = false ∧ mentioned fish = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 37).take 8 = ["איסרא", "דמזוני", "נקיד", "שמיה", "איסרא", "דעניותא", "נבל", "שמיה"]) ∧
    (steward p ≠ steward (!p) ∧ steward false = "נקיד") := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HangingFoodAndNamedStewards
