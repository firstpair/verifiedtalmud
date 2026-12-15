import VerifiedTalmud.Catalog
/-! 61b:1–2. Follow the translation in applying the minimum to both dimensions of each rectangular section. Assume adequate height and line up equal three-finger widths without overlap. -/
namespace Talmud.GarmentSectionsAndTheThreeFingerMinimum
open Catalog

def paragraph1 : List String := ["בודקו", "שכונות", "שכונות"]
def paragraph2 : List String := ["אבדה", "בו", "שכבת", "זרע", "חדש", "בודקו", "במחט", "שחוק", "בודקו", "בחמה", "תנא", "אין", "שכונה", "פחותה", "משלש", "אצבעות"]

def words : List String := paragraph1 ++ paragraph2
abbrev section62 (width height : Nat) := 3 ≤ width ∧ 3 ≤ height
abbrev strip62 (width pieces : Nat) := 3*pieces ≤ width

theorem textualCase (w h : Nat) :
    ((words.drop 0).take 3 = ["בודקו", "שכונות", "שכונות"] ∧
     (words.drop 14).take 5 = ["אין", "שכונה", "פחותה", "משלש", "אצבעות"]) ∧
    (w < 3 → ¬ section62 w h) := by
  refine ⟨by decide, ?_⟩
  unfold section62
  omega

theorem consequence (w n : Nat) :
    ((words.drop 14).take 5 = ["אין", "שכונה", "פחותה", "משלש", "אצבעות"]) ∧
    (strip62 w n ↔ n ≤ w / 3) := by
  refine ⟨by decide, ?_⟩
  unfold strip62
  omega

end Talmud.GarmentSectionsAndTheThreeFingerMinimum
