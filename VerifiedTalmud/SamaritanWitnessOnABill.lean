import VerifiedTalmud.Catalog
/-! 10a:4–5. The flag says the document is delivered against the woman’s will. Only divorce can be given against her will, so that case of retraction exists in divorce but not in betrothal. Kinds: 0 a bill of divorce, 1 a bill of manumission, 2 any other document. A Samaritan witness invalidates every document except bills of divorce and manumission. The Rabban Gamliel of the story, written ר"ג, is left unnamed. -/
namespace Talmud.SamaritanWitnessOnABill
open Catalog

def paragraph4 : List String := ["והא", "חזרה", "גופה", "איתא", "בקידושין", "בשליחות", "בעל", "כורחה", "דבגירושין", "איתא", "ובקידושין", "ליתא:"]
def paragraph5 : List String := ["מתני׳", "כל", "גט", "שיש", "עליו", "עד", "כותי", "פסול", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים", "מעשה", "שהביאו", "לפני", "ר\"ג", "לכפר", "עותנאי", "גט", "אשה", "והיו", "עדיו", "עדי", "כותים", "והכשיר:"]

def words : List String := paragraph4 ++ paragraph5
abbrev retractionDiffers (againstWill : Bool) : Bool := againstWill
abbrev validBill (kind : Nat) (samaritan : Bool) : Bool := !samaritan || decide (kind ≤ 1)

theorem textualCase (w : Bool) :
    ((words.drop 5).take 5 = ["בשליחות", "בעל", "כורחה", "דבגירושין", "איתא"]) ∧
    (retractionDiffers w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 13).take 12 = ["כל", "גט", "שיש", "עליו", "עד", "כותי", "פסול", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"]) ∧
    (validBill 2 true = false ∧ validBill 0 true = true ∧ validBill 1 true = true ∧ validBill 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamaritanWitnessOnABill
