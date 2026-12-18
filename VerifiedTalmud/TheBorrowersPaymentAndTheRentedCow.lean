import VerifiedTalmud.Catalog
/-! 35b:5. Assume natural death and the prescribed oath in the first ruling. Split a single payment into nonnegative shares without any other transfer. Rabbi Yose directs the value to the owner. Under conservation of the one payment, the two distributions coincide only at zero. -/
namespace Talmud.TheBorrowersPaymentAndTheRentedCow
open Catalog

def words : List String := ["מתני׳", "השוכר", "פרה", "מחבירו", "והשאילה", "לאחר", "ומתה", "כדרכה", "ישבע", "השוכר", "שמתה", "כדרכה", "והשואל", "ישלם", "לשוכר", "א\"ר", "יוסי", "כיצד", "הלה", "עושה", "סחורה", "בפרתו", "של", "חבירו", "אלא", "תחזור", "פרה", "לבעלים:"]

abbrev allocation2039 (owner renter value : Nat) := owner + renter = value

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (o r v : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 7 = ["ישבע", "השוכר", "שמתה", "כדרכה", "והשואל", "ישלם", "לשוכר"]) ∧
    (allocation2039 o r v → (r = v ↔ o = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation2039
  omega

theorem consequence (o r v : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 11 = ["כיצד", "הלה", "עושה", "סחורה", "בפרתו", "של", "חבירו", "אלא", "תחזור", "פרה", "לבעלים:"]) ∧
    (allocation2039 o r v → ((r = v ∧ o = v) ↔ v = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation2039
  omega

end Talmud.TheBorrowersPaymentAndTheRentedCow
