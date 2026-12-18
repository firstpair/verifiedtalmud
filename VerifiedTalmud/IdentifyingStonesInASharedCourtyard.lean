import VerifiedTalmud.Catalog
/-! 116b:5–6. A shared or public location already lacks exclusivity. In an individually assigned area, tolerating storage by the other partner defeats the proposed inference from location. Hold recognition by the claimant fixed. With three possible responses, uncertainty is the only remaining case in the opening argument. This does not decide the later general dispute. -/
namespace Talmud.IdentifyingStonesInASharedCourtyard
open Catalog

def paragraph5 : List String := ["וליחזי", "ברשות", "דמאן", "יתבן", "וליהוי", "אידך", "המוציא", "מחבירו", "עליו", "הראייה", "לא", "צריכא", "דייתבן", "בחצר", "דתרוייהו", "אי", "נמי", "ברשות", "הרבים", "ואיבעית", "אימא", "שותפין", "בכי", "האי", "גוונא", "לא", "קפדי", "אהדדי:"]
def paragraph6 : List String := ["אם", "היה", "אחד", "מהן", "מכיר", "כו':", "והלה", "מה", "טוען", "אי", "דקאמר", "אין", "פשיטא", "ואי", "לא", "אמר", "אין", "למה", "נוטל", "אלא", "דא\"ל", "איני", "יודע"]

def words : List String := paragraph5 ++ paragraph6
abbrev possession2040 (exclusive particular : Bool) := exclusive && particular
abbrev novel2040 (agrees denies : Bool) := !agrees && !denies

theorem textualCase (e p : Bool) :
    ((words.drop 12).take 3 = ["דייתבן", "בחצר", "דתרוייהו"] ∧
     (words.drop 21).take 7 = ["שותפין", "בכי", "האי", "גוונא", "לא", "קפדי", "אהדדי:"]) ∧
    (possession2040 e true ≠ possession2040 e p ↔ e = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (a d e p : Bool) :
    ((words.drop 37).take 4 = ["אי", "דקאמר", "אין", "פשיטא"] ∧
     (words.drop 47).take 4 = ["אלא", "דא\"ל", "איני", "יודע"]) ∧
    ((novel2040 a d && !possession2040 e p) = true ↔ a = false ∧ d = false ∧ (e = false ∨ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases e <;> cases p <;> decide

end Talmud.IdentifyingStonesInASharedCourtyard
