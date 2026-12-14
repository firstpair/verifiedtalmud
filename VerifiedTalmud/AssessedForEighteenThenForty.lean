import VerifiedTalmud.Catalog
/-! 22b:4–5. Once flogging has begun the first assessment stands; the second flag marks a higher later assessment. He is exempt from the forty and keeps the lower assessment. -/
namespace Talmud.AssessedForEighteenThenForty
open Catalog

def paragraph4 : List String := ["אין", "אומדין", "אלא", "במכות", "הראויות", "וכו':", "לקה", "אין", "לא", "לקה", "לא"]
def paragraph5 : List String := ["ורמינהו", "אמדוהו", "לקבל", "ארבעים", "וחזרו", "ואמדו", "שאין", "יכול", "לקבל", "ארבעים", "פטור", "אמדוהו", "לקבל", "שמונה", "עשרה", "וחזרו", "ואמדוהו", "שיכול", "לקבל", "ארבעים", "פטור"]

def words : List String := paragraph4 ++ paragraph5
abbrev keepsFirst (struck higherLater : Bool) := struck || !higherLater
abbrev lashesGiven (first later : Nat) : Nat := min first later

theorem textualCase (h : Bool) :
    ((words.drop 6).take 5 = ["לקה", "אין", "לא", "לקה", "לא"]) ∧
    (keepsFirst true h = true ∧ keepsFirst false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 22).take 10 = ["אמדוהו", "לקבל", "שמונה", "עשרה", "וחזרו", "ואמדוהו", "שיכול", "לקבל", "ארבעים", "פטור"]) ∧
    (lashesGiven 18 40 = 18 ∧ lashesGiven 40 18 = 18) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AssessedForEighteenThenForty
