import VerifiedTalmud.Catalog
/-! 91b:8. Assume one bill, one receipt, and one document per person. The woman remarried. The stated exchange leaves her without the bill and the man without the receipt. Model an accurate reading before reliance. The answer identifies that available check in response to the plea that nothing could have been done. -/
namespace Talmud.TheReceiptInPlaceOfTheDivorceDocument
open Catalog

def words : List String := ["ולאחר", "זמן", "הרי", "הגט", "יוצא", "מתחת", "ידי", "האיש", "ושובר", "מתחת", "ידי", "האשה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה", "ואמאי", "נימא", "מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאקרויי", "לגיטא"]

abbrev switched949 (manHasGet womanHasReceipt : Bool) := manHasGet && womanHasReceipt
abbrev detected949 (m w readDoc : Bool) := switched949 m w && readDoc

theorem textualCase (m w : Bool) :
    ((words.drop 3).take 9 = ["הגט", "יוצא", "מתחת", "ידי", "האיש", "ושובר", "מתחת", "ידי", "האשה"] ∧
     (words.drop 12).take 3 = ["תצא", "מזה", "ומזה"]) ∧
    (switched949 m w = true ↔ (!w) = false ∧ (!m) = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (m w r : Bool) :
    ((words.drop 21).take 8 = ["מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאקרויי", "לגיטא"]) ∧
    (switched949 m w = true → (detected949 m w r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> cases r <;> decide

end Talmud.TheReceiptInPlaceOfTheDivorceDocument
