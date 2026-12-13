import VerifiedTalmud.Catalog
/-! 42b:15. Assume quantities measured from a common zero and a positive admission of less than the claim. A marked admission with a positive disputed balance is equivalent to splitting the claim into those two positive amounts. In whole units, distinct positive partial admissions require a claim of at least three units. Conversely, for such a claim one and two both fit. -/
namespace Talmud.TheTwoLandmarksOfTheDeposit
open Catalog

def words : List String := ["אין", "נשבעין", "אלא", "על", "דבר", "שבמדה", "ושבמשקל", "ושבמנין", "כיצד", "בית", "מלא", "מסרתי", "לך", "וכיס", "מלא", "מסרתי", "לך", "והלה", "אומר", "איני", "יודע", "אלא", "מה", "שהנחת", "אתה", "נוטל", "פטור", "זה", "אומר", "עד", "הזיז", "וזה", "אומר", "עד", "החלון", "חייב:"]

def partialAdmission (claimed conceded : Nat) := 0 < conceded ∧ conceded < claimed

theorem textualCase (x y : Nat) :
    ((words.drop 0).take 8 = ["אין", "נשבעין", "אלא", "על", "דבר", "שבמדה", "ושבמשקל", "ושבמנין"] ∧
     (words.drop 27).take 9 = ["זה", "אומר", "עד", "הזיז", "וזה", "אומר", "עד", "החלון", "חייב:"]) ∧
    (partialAdmission x y ↔ 0 < y ∧ 0 < x-y ∧ y+(x-y) = x) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  omega

theorem consequence (x a b : Nat) :
    ((words.drop 9).take 4 = ["בית", "מלא", "מסרתי", "לך"] ∧
     (words.drop 29).take 6 = ["עד", "הזיז", "וזה", "אומר", "עד", "החלון"]) ∧
    (partialAdmission x a → partialAdmission x b → a ≠ b → 3 ≤ x ∧ partialAdmission x 1 ∧ partialAdmission x 2) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  omega

end Talmud.TheTwoLandmarksOfTheDeposit
