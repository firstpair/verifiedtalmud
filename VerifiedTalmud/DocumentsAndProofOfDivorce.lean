import VerifiedTalmud.Catalog
/-! 89a:8. Give the divorce instrument the principal and the contract the increment as in Rav’s division. Losing the former leaves a positive documentary claim exactly when there is an increment. This is the objection before denial of divorce is considered. The list pairs two cases missing supporting documents. After addressing Shmuel’s reading, Rav Yosef explains how the first dispute can persist under Rav. In the absence of the bill, independent witnesses to the divorce make the difference. No rule about the second debt is inferred. -/
namespace Talmud.DocumentsAndProofOfDivorce
open Catalog

def words : List String := ["תנן", "כתובה", "ואין", "עמה", "גט", "היא", "אומרת", "אבד", "גיטי", "והוא", "אומר", "אבד", "שוברי", "וכן", "בע\"ח", "שהוציא", "שטר", "חוב", "ואין", "עמו", "פרוזבול", "הרי", "אלו", "לא", "יפרעו"]
def context89ap7 : List String := ["ואף", "רב", "הדר", "ביה", "דאמר", "רב", "בין", "במקום", "שכותבין", "בין", "במקום", "שאין", "כותבין", "גט", "גובה", "עיקר", "כתובה", "גובה", "תוספת", "וכל", "הרוצה", "להשיב", "יבא", "וישיב"]
def context89ap9 : List String := ["בשלמא", "לשמואל", "מוקי", "לה", "במקום", "שאין", "כותבין", "ואמר", "כתבתי", "דאמרי'", "ליה", "אייתי", "ראיה", "ואי", "לא", "מייתי", "ראיה", "אמרינן", "ליה", "זיל", "פרעיה"]
def context89ap11 : List String := ["אמר", "רב", "יוסף", "הכא", "במאי", "עסקינן", "כשאין", "שם", "עדי", "גירושין", "מיגו", "דיכול", "למימר", "לא", "גירשתיה"]


def originalClaim (bill contract : Bool) (base extra : Nat) :=
  (if bill then base else 0) + (if contract then extra else 0)
def supported (witnesses bill : Bool) := witnesses || bill

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context89ap7.drop 4).take 2 = ["דאמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context89ap9.drop 0).take 2 = ["בשלמא", "לשמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context89ap11.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem residual (b x : Nat) :
    (inPassage «rav» = true ∧
     (context89ap7.drop 13).take 6 = ["גט", "גובה", "עיקר", "כתובה", "גובה", "תוספת"] ∧
     (words.drop 1).take 12 = ["כתובה", "ואין", "עמה", "גט", "היא", "אומרת", "אבד", "גיטי", "והוא", "אומר", "אבד", "שוברי"]) ∧
    (originalClaim false true b x = x ∧ (0 < originalClaim false true b x ↔ x ≠ 0)) := by
  refine ⟨by decide, ?_⟩
  simp [originalClaim] <;> omega

theorem evidence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (context89ap11.drop 6).take 4 = ["כשאין", "שם", "עדי", "גירושין"] ∧
     (words.drop 13).take 12 = ["וכן", "בע\"ח", "שהוציא", "שטר", "חוב", "ואין", "עמו", "פרוזבול", "הרי", "אלו", "לא", "יפרעו"]) ∧
    (supported w false ≠ supported w true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DocumentsAndProofOfDivorce
