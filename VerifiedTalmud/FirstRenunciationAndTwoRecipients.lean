import VerifiedTalmud.Catalog
/-! 69b:17–21. Read the clause as an original grant to one person. It is consistent with both allowing and disallowing a return transfer. The attempted second step depends on a right at the first grant, absent for two recipients. The continuation rejects barring two givers merely to prevent confusion with that case. -/
namespace Talmud.FirstRenunciationAndTwoRecipients
open Catalog

def paragraph17 : List String := ["ש\"מ", "מבטלין", "וחוזרין", "ומבטלין"]
def paragraph18 : List String := ["הכי", "קאמר", "נתנו", "לו", "רשותן", "מעיקרא", "הוא", "מותר", "והן", "אסורין:"]
def paragraph19 : List String := ["היו", "שנים", "אוסרין", "זה", "על", "זה", "פשיטא", "לא", "צריכא", "דהדר", "חד", "מינייהו", "ובטיל", "ליה", "לחבריה", "מהו", "דתימא", "לישתרי", "קמ\"ל", "דכיון", "דבעידנא", "דבטיל", "לא", "הוה", "ליה", "שריותא", "בהאי", "חצר:"]
def paragraph20 : List String := ["שאחד", "נותן", "רשות", "הא", "תו", "למה", "לי", "אי", "נותן", "תנינא", "אי", "נוטל", "תנינא"]
def paragraph21 : List String := ["סיפא", "איצטריכא", "ליה", "שנים", "נותנין", "רשות", "הא", "נמי", "פשיטא", "מהו", "דתימא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context70ap1 : List String := ["ליגזר", "דילמא", "אתי", "לבטולי", "להו", "קמ\"ל:"]
def receipt (initial allowReturn : Bool) (recipients : Nat) :=
  (initial || allowReturn) && recipients == 1
def grant (givers : Nat) (guardPair : Bool) :=
  (givers == 1) || (givers == 2 && !guardPair)

theorem textualCase (back : Bool) :
    ((words.drop 0).take 4 = ["ש\"מ", "מבטלין", "וחוזרין", "ומבטלין"] ∧
     (words.drop 6).take 8 = ["נתנו", "לו", "רשותן", "מעיקרא", "הוא", "מותר", "והן", "אסורין:"]) ∧
    ((context70ap1.drop 0).take 6 = ["ליגזר", "דילמא", "אתי", "לבטולי", "להו", "קמ\"ל:"] ∧ (receipt true back 1 = true ∧ (receipt false back 1 = true ↔ back = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases back <;> decide

theorem consequence (back : Bool) :
    ((words.drop 14).take 6 = ["היו", "שנים", "אוסרין", "זה", "על", "זה"] ∧
     (words.drop 23).take 6 = ["דהדר", "חד", "מינייהו", "ובטיל", "ליה", "לחבריה"] ∧
     (words.drop 34).take 6 = ["דבעידנא", "דבטיל", "לא", "הוה", "ליה", "שריותא"] ∧
     (words.drop 42).take 3 = ["שאחד", "נותן", "רשות"] ∧
     (words.drop 58).take 3 = ["שנים", "נותנין", "רשות"]) ∧
    ((context70ap1.drop 0).take 6 = ["ליגזר", "דילמא", "אתי", "לבטולי", "להו", "קמ\"ל:"] ∧ (receipt true back 2 = false ∧ grant 1 true = true ∧ grant 2 true = false ∧ grant 2 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases back <;> decide

end Talmud.FirstRenunciationAndTwoRecipients
