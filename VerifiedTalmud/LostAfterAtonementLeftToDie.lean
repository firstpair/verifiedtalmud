import VerifiedTalmud.Catalog
/-! 22a:10–11. The first flag marks that the sin offering was lost (or blemished, or past its year), the second that it was found after the owner achieved atonement. Then it is left to die; before atonement it grazes until blemished. Rava says both the blemished animal and the one past its year must be taught, since neither could be inferred from the other: two cases. -/
namespace Talmud.LostAfterAtonementLeftToDie
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רבא", "הכי", "קתני", "עברה", "שנתה", "ואבדה", "או", "אבדה", "ונמצאת", "בעלת", "מום", "אחר", "שכיפרו", "הבעלים", "מתה", "קודם", "שכיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותימכר"]
def paragraph11 : List String := ["וצריך", "למיתני", "אם", "אבדה", "גבי", "בעלת", "מום", "[וגבי", "עברה", "שנתה]", "דאי", "תנא", "גבי", "שעיברה", "שנתה", "הוה", "אמינא", "התם", "הוא", "דמהניא", "לה", "אבדה", "משום", "דלא", "חזיא", "למילתה", "אבל", "בעלת", "מום", "דאי", "לא", "מומא", "חזיא", "אימא", "לא", "תהני", "ליה", "אבדה"]

def words : List String := paragraph10 ++ paragraph11
abbrev leftToDie (lostOrBlemished afterAtonement : Bool) : Bool := lostOrBlemished && afterAtonement
abbrev casesTaught (blemished yearPassed : Bool) : Nat := (if blemished then 1 else 0) + (if yearPassed then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 11 = ["עברה", "שנתה", "ואבדה", "או", "אבדה", "ונמצאת", "בעלת", "מום", "אחר", "שכיפרו", "הבעלים"]) ∧
    (leftToDie l a = true ↔ l = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 7 = ["וצריך", "למיתני", "אם", "אבדה", "גבי", "בעלת", "מום"]) ∧
    (casesTaught true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostAfterAtonementLeftToDie
