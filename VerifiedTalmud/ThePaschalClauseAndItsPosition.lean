import VerifiedTalmud.Catalog
import VerifiedTalmud.OwnerAndOfferingInFourServices
/-! 7b:20–22, 7b:23–24, 7b:25–26. Rav Ashi requires an explicit comparison in place of Rav Safra’s shortcut. Use the four-service model to transfer the full scope from the prescribed intention for peace offerings to indispensable paschal intention. Compare a condition at slaughter with the later reference after burning the portions of the guilt offering. Model the baraita’s contrast in whether the omission invalidates. Count only the two steps established at this point. The new verse adds receipt to slaughter. Later acts await the continuation. -/
namespace Talmud.ThePaschalClauseAndItsPosition
open Catalog

def paragraph20 : List String := ["ותניא", "(ויקרא", "ז,", "לח)", "ביום", "צותו", "את", "בני", "ישראל", "להקריב", "את", "קרבניהם", "זה", "בכור", "ומעשר", "ופסח"]
def paragraph21 : List String := ["הקישו", "הכתוב", "לשלמים", "מה", "שלמים", "בין", "שינוי", "קודש", "בין", "שינוי", "בעלים", "בעינן", "למצוה", "אף", "כל", "בין", "שינוי", "קודש", "בין", "שינוי", "בעלים", "למצוה"]
def paragraph22 : List String := ["וכשלמים", "מה", "שלמים", "בין", "זביחה", "בין", "שאר", "עבודות", "לא", "חלקת", "בהן", "למצוה", "אף", "פסח", "לא", "תחלוק", "בו", "בין", "זביחה", "לשאר", "עבודות", "לעכב", "(משום", "שנאמר", "הוא", "בזביחה", "אינו", "אלא", "לעכב)"]
def paragraph23 : List String := ["אלא", "הוא", "למה", "לי"]
def paragraph24 : List String := ["כדתניא", "נאמר", "בפסח", "הוא", "בשחיטה", "לעכב", "אבל", "אשם", "לא", "נאמר", "בו", "הוא", "אלא", "לאחר", "הקטרת", "אימורין", "והוא", "עצמו", "שלא", "הוקטרו", "אימוריו", "כשר:"]
def paragraph25 : List String := ["חטאת", "מנלן", "דכתיב", "(ויקרא", "ד,", "לג)", "ושחט", "אותה", "לחטאת", "שתהא", "שחיטה", "לשם", "חטאת"]
def paragraph26 : List String := ["אשכחן", "שחיטה", "קבלה", "מנלן", "דכתיב"]
def context7bp19 : List String := ["רב", "אשי", "אמר", "הואיל", "וגלי", "גלי", "לא", "אמרינן", "אלא", "[עבודות]", "מנלן", "דכתיב", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "וגו'"]
def context7bp17 : List String := ["אלא", "אמר", "רב", "ספרא", "וזבחת", "פסח", "לכדרב", "נחמן", "שמור", "את", "חדש", "האביב", "למצוה", "בשינוי", "קודש", "ואמרתם", "זבח", "פסח", "בשינוי", "בעלים", "למצוה", "הוא", "לעכב", "בין", "הכא", "והכא"]
def context8ap1 : List String := ["(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת", "שתהא", "קבלה", "לשם", "חטאת"]
def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26

open OwnerAndOfferingInFourServices
def early (atSlaughter : Bool) (missing : Bool) := atSlaughter && missing
def found (a : Act) := decide (a = .slaughter ∨ a = .receive)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context7bp19.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rav-safra» then decide ((context7bp17.drop 2).take 2 = ["רב", "ספרא"]) else
  false

theorem fromPeaceOfferings :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-safra» = true ∧
     (context7bp19.drop 3).take 5 = ["הואיל", "וגלי", "גלי", "לא", "אמרינן"] ∧
     (words.drop 12).take 4 = ["זה", "בכור", "ומעשר", "ופסח"] ∧
     (words.drop 21).take 6 = ["בין", "שינוי", "קודש", "בין", "שינוי", "בעלים"] ∧
     (words.drop 50).take 5 = ["אף", "פסח", "לא", "תחלוק", "בו"]) ∧
    (∀ a, extended true a = true ∧ (extended false a = true ↔ a = .slaughter)) := by
  refine ⟨by decide, ?_⟩
  intro a
  cases a <;> decide

theorem positionOfThePronoun (m : Bool) :
    ((words.drop 67).take 4 = ["אלא", "הוא", "למה", "לי"] ∧
     (words.drop 72).take 5 = ["נאמר", "בפסח", "הוא", "בשחיטה", "לעכב"] ∧
     (words.drop 89).take 4 = ["שלא", "הוקטרו", "אימוריו", "כשר:"]) ∧
    (early true m ≠ early false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem nextAct (a : Act) :
    ((context8ap1.drop 7).take 4 = ["שתהא", "קבלה", "לשם", "חטאת"] ∧
     (words.drop 99).take 3 = ["ושחט", "אותה", "לחטאת"] ∧
     (words.drop 106).take 4 = ["אשכחן", "שחיטה", "קבלה", "מנלן"]) ∧
    (found a ≠ extended false a ↔ a = .receive) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThePaschalClauseAndItsPosition
