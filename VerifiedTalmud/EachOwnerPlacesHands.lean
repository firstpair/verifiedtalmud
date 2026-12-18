import VerifiedTalmud.Catalog
/-! 94a:1–3. Waving applies to more kinds of objects. Compare a living offering suitable for both. Count one representative for waving and every owner for placing hands. With at least one owner, importing the representative rule for waving would omit every owner beyond the first. -/
namespace Talmud.EachOwnerPlacesHands
open Catalog

def paragraph1 : List String := ["בחיים", "ובשחוטין", "ובדבר", "שיש", "בו", "רוח", "חיים", "ובדבר", "שאין", "בו", "רוח", "חיים", "מה", "שאין", "כן", "בסמיכה:"]
def paragraph2 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "א,", "ג)", "קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה"]
def paragraph3 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "תנופה", "שנתרבתה", "בשחוטין", "נתמעטה", "בחוברין", "סמיכה", "שלא", "נתרבתה", "בשחוטין", "אינו", "דין", "שתתמעט", "בחוברין", "תלמוד", "לאמר", "קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev hands1449 (owners : Nat) := owners
abbrev waves1449 (owners : Nat) := min 1 owners

theorem textualCase (n : Nat) :
    ((words.drop 0).take 12 = ["בחיים", "ובשחוטין", "ובדבר", "שיש", "בו", "רוח", "חיים", "ובדבר", "שאין", "בו", "רוח", "חיים"] ∧
     (words.drop 22).take 6 = ["קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה"]) ∧
    (hands1449 n > waves1449 n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold hands1449 waves1449
  omega

theorem consequence (n : Nat) :
    ((words.drop 33).take 5 = ["תנופה", "שנתרבתה", "בשחוטין", "נתמעטה", "בחוברין"] ∧
     (words.drop 46).take 8 = ["תלמוד", "לאמר", "קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה"]) ∧
    (1 ≤ n → hands1449 n - waves1449 n = n-1 ∧ waves1449 n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold hands1449 waves1449
  omega

end Talmud.EachOwnerPlacesHands
