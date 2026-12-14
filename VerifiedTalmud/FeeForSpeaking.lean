import VerifiedTalmud.Catalog
/-! 69b:5–6. The flags record that the payment comes from the borrower and that it goes to the lender. Rav Pappa applies the rule to his son’s case, where the payment did not come from the borrower. -/
namespace Talmud.FeeForSpeaking
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "שרי", "ליה", "לאיניש", "למימר", "ליה", "לחבריה", "הילך", "ד'", "זוזי", "ואוזפיה", "לפלניא", "זוזי", "לא", "אסרה", "תורה", "אלא", "רבית", "הבאה", "מלוה", "למלוה", "ואמר", "רבא", "שרי", "ליה", "לאיניש", "למימר", "ליה", "לחבריה", "שקיל", "לך", "ארבעה", "זוזי", "וא\"ל", "לפלוני", "לאוזפן", "זוזי", "מ\"ט", "שכר", "אמירה", "קא", "שקיל"]
def paragraph6 : List String := ["כי", "הא", "דאבא", "מר", "בריה", "דרב", "פפא", "הוה", "שקיל", "אוגנא", "דקירא", "מקיראי", "וא\"ל", "לאבוה", "אוזפינהו", "זוזי", "אמרו", "ליה", "רבנן", "לרב", "פפא", "אכיל", "בריה", "דמר", "רביתא", "אמר", "להו", "כל", "כי", "האי", "רביתא", "ניכול", "לא", "אסרה", "תורה", "אלא", "רבית", "הבאה", "מלוה", "למלוה", "הכא", "שכר", "אמירה", "קא", "שקיל", "ושרי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden (fromBorrower toLender : Bool) := fromBorrower && toLender

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 62).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (b l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 8 = ["לא", "אסרה", "תורה", "אלא", "רבית", "הבאה", "מלוה", "למלוה"]) ∧
    (forbidden b l = true ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 83).take 6 = ["הכא", "שכר", "אמירה", "קא", "שקיל", "ושרי:"]) ∧
    (forbidden false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FeeForSpeaking
