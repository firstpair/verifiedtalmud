import VerifiedTalmud.Catalog
import VerifiedTalmud.BloodAtTheWrongLocation
/-! 26b:2, 26b:3–4, 26b:5, 26b:6–7, 26b:12. Reuse the earlier distinction between blood reaching the altar and reaching its proper place. Under this reading atonement does not by itself permit the meat. Model a further effective collection as requiring remaining life blood and unfinished atonement. A completed application makes the remaining quantity alone insufficient. In this reply the first placement by an unfit person leaves atonement incomplete. Assume there is no further defect. Test the proposed additional fault, then distinguish Rava’s qualification that from receipt onward an unfit actor’s intent does not count. The suggested explanation is provisional. In the two cases of the baraita, record invalidity and the stated karet consequence separately. The second coordinate follows timing when the remaining requirements for piggul hold. -/
namespace Talmud.RepeatingReceiptAfterMisplacement
open Catalog

def paragraph2 : List String := ["אי", "הכי", "בשר", "נמי", "אמר", "קרא", "לכפר", "לכפרה", "נתתיו", "ולא", "לדבר", "אחר"]
def paragraph3 : List String := ["אלמא", "קסבר", "שלא", "במקומו", "כמקומו", "דמי", "תנן", "באידך", "פירקין", "נתנו", "על", "הכבש", "שלא", "כנגד", "היסוד", "נתן", "את", "הניתנין", "למטה", "למעלה", "ואת", "הניתנין", "למעלה", "למטה", "ואת", "הניתנין", "בפנים", "בחוץ", "ואת", "הניתנין", "בחוץ", "בפנים", "אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל"]
def paragraph4 : List String := ["ואי", "ס\"ד", "שלא", "במקומו", "כמקומו", "למה", "לי", "יחזור", "הכשר", "ויקבל", "וכי", "תימא", "להתיר", "בשר", "באכילה", "מי", "איכא", "זריקה", "דלא", "מכפרת", "ושריא", "בשר", "באכילה"]
def paragraph5 : List String := ["אי", "דיהביה", "כשר", "ה\"נ", "הכא", "במאי", "עסקינן", "דיהביה", "פסול"]
def paragraph6 : List String := ["וליהוי", "דחוי", "דתנן", "וכולן", "שקיבלו", "חוץ", "לזמנו", "וחוץ", "למקומו", "אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל", "קיבלו", "אין", "זרקו", "לא", "מ\"ט", "לאו", "משום", "דהוי", "דחוי"]
def paragraph7 : List String := ["לא", "משום", "דפסיל", "במחשבה"]
def paragraph12 : List String := ["מיתיבי", "חישב", "ליתן", "את", "הניתנין", "למעלה", "למטה", "למטה", "למעלה", "לאלתר", "כשר", "(למחר", "פסול)", "חזר", "וחישב"]
def context26bp1 : List String := ["גמ׳", "אמר", "שמואל", "פסול", "בשר", "אבל", "בעלים", "נתכפרו", "מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "על", "המזבח", "לכפר", "כיון", "שהגיע", "דם", "למזבח", "נתכפרו", "בעלים"]
def context26bp8 : List String := ["אי", "הכי", "קבלה", "נמי", "ועוד", "מי", "פסלה", "מחשבה", "והאמר", "רבא", "אין", "מחשבה", "מועלת", "אלא", "במי", "שראוי", "לעבודה", "ובדבר", "הראוי", "לעבודה", "ובמקום", "הראוי", "לעבודה"]
def context26bp11 : List String := ["הא", "קמ\"ל", "דמקבלה", "ואילך", "לא", "פסלה", "מחשבה", "מ\"ט", "כדרבא"]
def context27ap1 : List String := ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph12

def repeatable (remaining completed otherFault : Bool) := remaining && !completed && !otherFault
def timing (delayed : Bool) := (true, delayed)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context26bp1.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rava» then decide ((context26bp8.drop 8).take 2 = ["והאמר", "רבא"]) else
  false

theorem limitedEffect (altar proper : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context26bp1.drop 21).take 6 = ["כיון", "שהגיע", "דם", "למזבח", "נתכפרו", "בעלים"] ∧
     (words.drop 7).take 5 = ["לכפרה", "נתתיו", "ולא", "לדבר", "אחר"]) ∧
    ((altar = true ∧ BloodAtTheWrongLocation.meat altar proper = false) ↔ altar = true ∧ proper = false) := by
  refine ⟨by decide, ?_⟩
  cases altar <;> cases proper <;> decide

theorem noSecondAtonement (left : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 7 = ["אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל"] ∧
     (words.drop 66).take 8 = ["מי", "איכא", "זריקה", "דלא", "מכפרת", "ושריא", "בשר", "באכילה"]) ∧
    (repeatable left true false = false ∧ (repeatable left false false ≠ repeatable left true false ↔ left = true)) := by
  refine ⟨by decide, ?_⟩
  cases left <;> decide

theorem unfitActor (left fit : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 78).take 5 = ["הכא", "במאי", "עסקינן", "דיהביה", "פסול"]) ∧
    (repeatable left fit false = true ↔ left = true ∧ fit = false) := by
  refine ⟨by decide, ?_⟩
  cases left <;> cases fit <;> decide

theorem distinctDefect (left bad : Bool) :
    (inPassage «rava» = true ∧
     (context26bp11.drop 2).take 5 = ["דמקבלה", "ואילך", "לא", "פסלה", "מחשבה"] ∧
     (words.drop 104).take 4 = ["לאו", "משום", "דהוי", "דחוי"] ∧
     (words.drop 108).take 4 = ["לא", "משום", "דפסיל", "במחשבה"]) ∧
    (repeatable left false bad ≠ repeatable left false false ↔ left = true ∧ bad = true) := by
  refine ⟨by decide, ?_⟩
  cases left <;> cases bad <;> decide

theorem laterIntention (later : Bool) :
    ((context27ap1.drop 0).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"] ∧
     (context27ap1.drop 6).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"] ∧
     (words.drop 121).take 2 = ["לאלתר", "כשר"] ∧
     (words.drop 125).take 2 = ["חזר", "וחישב"]) ∧
    ((timing later).1 = true ∧ ((timing later).2 = true ↔ later = true)) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.RepeatingReceiptAfterMisplacement
