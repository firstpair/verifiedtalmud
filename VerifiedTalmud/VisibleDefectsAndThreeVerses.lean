import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:14–18. In Rav Aḥa Sava’s exchange with Rav Ashi, treat the visible feature shared by the two examples as a possible restriction on the inference. Test when a stricter ordinary-use rule can no longer suffice. Partition the possible onset relative to initial fitness and consecration. The first proposed reading reaches only the never-fit animal. The rod comparison also reaches a later loss before dedication. The remaining case calls for the cattle verse. -/
namespace Talmud.VisibleDefectsAndThreeVerses
open Catalog

def paragraph14 : List String := ["ואלא", "פריך", "הכי", "מה", "להצד", "השוה", "שבהן", "שכן", "מומן", "ניכר", "תאמר", "בטריפה", "שכן", "אין", "מומה", "ניכר", "מש\"ה", "איצטריך", "קרא"]
def paragraph15 : List String := ["וטריפה", "מהכא", "נפקא", "מהתם", "נפקא", "(יחזקאל", "מה,", "טו)", "ממשקה", "ישראל", "מן", "המותר", "לישראל"]
def paragraph16 : List String := ["(ויקרא", "כז,", "כח)", "מכל", "אשר", "יעבור", "תחת", "השבט", "נפקא", "פרט", "לטריפה", "שאינה", "עוברת"]
def paragraph17 : List String := ["צריכי", "דאי", "ממשקה", "ישראל", "ה\"א", "למעוטי", "היכא", "דלא", "היתה", "לה", "שעת", "הכושר", "דומיא", "דערלה", "וכלאי", "הכרם", "אבל", "היתה", "לה", "שעת", "הכושר", "אימא", "תתכשר", "כתב", "רחמנא", "כל", "אשר", "יעבור"]
def paragraph18 : List String := ["ואי", "כתב", "רחמנא", "כל", "אשר", "יעבור", "הוה", "אמינא", "למעוטי", "היכא", "דנטרפה", "ולבסוף", "הקדישה", "דומיא", "דמעשר", "אבל", "הקדישה", "ולבסוף", "נטרפה", "דבעידנא", "דאקדשה", "הוה", "חזיא", "אימא", "תתכשר", "כתב", "רחמנא", "מן", "הבקר", "צריכי:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context6ap7 : List String := ["אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי", "יוצא", "דופן", "יוכיח", "שלא", "עשה", "בו", "מקריבין", "כקריבין", "ומותר", "להדיוט", "ואסור", "לגבוה"]
def context6ap10 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמותרים", "להדיוט", "ואסורים", "לגבוה", "וכ\"ש", "טרפה", "שאסורה", "להדיוט", "תהא", "אסורה", "לגבוה"]
def canExtend (ordinaryForbidden visible requireVisible : Bool) :=
  ordinaryForbidden && (!requireVisible || visible)
inductive Stage where
  | neverFit | beforeDedication | afterDedication
  deriving DecidableEq
def fromDrink (s : Stage) := s == .neverFit
def fromRod (s : Stage) := s != .afterDedication
def finalCase (s : Stage) := s == .afterDedication
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context6ap7.drop 5).take 2 = ["לרב", "אשי"]) else
  if p = «rav-aha-sava» then decide ((context6ap7.drop 2).take 3 = ["רב", "אחא", "סבא"]) else
  false

theorem textualCase (blocked visible : Bool) :
    (inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 7 = ["מה", "להצד", "השוה", "שבהן", "שכן", "מומן", "ניכר"] ∧
     (words.drop 10).take 9 = ["תאמר", "בטריפה", "שכן", "אין", "מומה", "ניכר", "מש\"ה", "איצטריך", "קרא"]) ∧
    (((context6ap10.drop 12).take 7 = ["הצד", "השוה", "שבהן", "שמותרים", "להדיוט", "ואסורים", "לגבוה"]) ∧ (canExtend blocked visible false ≠ canExtend blocked visible true ↔ blocked = true ∧ visible = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases blocked <;> cases visible <;> decide

theorem consequence (s : Stage) :
    ((words.drop 27).take 5 = ["ממשקה", "ישראל", "מן", "המותר", "לישראל"] ∧
     (words.drop 35).take 5 = ["מכל", "אשר", "יעבור", "תחת", "השבט"] ∧
     (words.drop 51).take 6 = ["היכא", "דלא", "היתה", "לה", "שעת", "הכושר"] ∧
     (words.drop 61).take 7 = ["אבל", "היתה", "לה", "שעת", "הכושר", "אימא", "תתכשר"] ∧
     (words.drop 82).take 4 = ["היכא", "דנטרפה", "ולבסוף", "הקדישה"] ∧
     (words.drop 88).take 4 = ["אבל", "הקדישה", "ולבסוף", "נטרפה"] ∧
     (words.drop 98).take 5 = ["כתב", "רחמנא", "מן", "הבקר", "צריכי:"]) ∧
    ((fromDrink s = true → fromRod s = true) ∧ (fromRod s ≠ fromDrink s ↔ s = .beforeDedication) ∧ (fromRod s = false ↔ finalCase s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VisibleDefectsAndThreeVerses
