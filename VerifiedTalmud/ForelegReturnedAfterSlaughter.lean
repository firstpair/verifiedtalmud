import VerifiedTalmud.Catalog
/-! 68b:3–5. The first flag says the foreleg was brought back before the slaughter, the second that the flesh in question is at the place of the cut. If it was brought back first, all is permitted; otherwise only the place of the cut is forbidden. The first flag says the foreleg was returned after the slaughter, the second that the flesh is at the place of the cut. Only that place is forbidden. -/
namespace Talmud.ForelegReturnedAfterSlaughter
open Catalog

def paragraph3 : List String := ["קתני", "מיהא", "רישא", "הוציא", "עובר", "את", "ידו", "והחזירה", "ואחר", "כך", "שחט", "את", "אמו", "מותר", "באכילה", "מאי", "לאו", "אאבר", "לא", "אעובר"]
def paragraph4 : List String := ["אי", "אעובר", "אימא", "סיפא", "שחט", "את", "אמו", "ואחר", "כך", "החזירו", "אסור", "באכילה", "ואי", "עובר", "אמאי", "אסור"]
def paragraph5 : List String := ["כדאמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך", "הכא", "נמי", "לא", "נצרכה", "אלא", "למקום", "חתך"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev fetusPermitted (returnedBeforeSlaughter atCut : Bool) := returnedBeforeSlaughter || !atCut
abbrev cutPlaceForbidden (returnedAfter atCut : Bool) := returnedAfter && atCut

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 36).take 5 = ["כדאמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 8 = ["והחזירה", "ואחר", "כך", "שחט", "את", "אמו", "מותר", "באכילה"]) ∧
    (fetusPermitted r c = true ↔ r = true ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 41).take 5 = ["לא", "נצרכה", "אלא", "למקום", "חתך"]) ∧
    (cutPlaceForbidden r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.ForelegReturnedAfterSlaughter
