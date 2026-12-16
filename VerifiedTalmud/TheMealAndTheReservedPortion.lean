import VerifiedTalmud.Catalog
/-! 67b:21–22. Count portions as a model of the narrative. Rav Sheshet sets one piece aside in his scarf. A meal with more than one piece still permits eating. The search follows on 68a. With one piece retained and the balance consumed, finding that piece implies no consumption only in the single-piece case. -/
namespace Talmud.TheMealAndTheReservedPortion
open Catalog

def paragraph21 : List String := ["אמר", "ליה", "אי", "הכי", "ליעבדו", "קמיה", "(שמעיה)", "דמר", "וליכול", "א\"ל", "לחיי", "קריבו", "תכא", "קמייהו", "ואייתו", "קמיה", "בישרא", "ואותיבו", "קמיה", "ריסתנא", "דחנקא", "חמתא", "גששיה", "ושקלה", "כרכה", "בסודריה"]
def paragraph22 : List String := ["לבתר", "דאכיל", "אמרי", "ליה"]

def words : List String := paragraph21 ++ paragraph22
abbrev eaten138 (served reserved : Nat) := served - reserved

theorem textualCase (n : Nat) :
    ((words.drop 22).take 4 = ["גששיה", "ושקלה", "כרכה", "בסודריה"] ∧
     (words.drop 26).take 2 = ["לבתר", "דאכיל"]) ∧
    (1 < n → 0 < eaten138 n 1 ∧ eaten138 n 1 < n) := by
  refine ⟨by decide, ?_⟩
  unfold eaten138; omega

theorem consequence (n : Nat) :
    ((words.drop 24).take 2 = ["כרכה", "בסודריה"] ∧
     (words.drop 26).take 4 = ["לבתר", "דאכיל", "אמרי", "ליה"]) ∧
    (0 < n → (eaten138 n 1 = 0 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold eaten138; omega

end Talmud.TheMealAndTheReservedPortion
