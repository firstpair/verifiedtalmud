import VerifiedTalmud.Catalog
/-! 17b:15–17. Automatic ownership at death is the counterfactual Torah-law premise. Compare division before and after receipt. The exception covers division of this inheritance before possession. A business partnership never qualifies. -/
namespace Talmud.DivisionBeforeTheConvertTakesPossession
open Catalog

def paragraph15 : List String := ["דתנן", "גר", "ועובד", "כוכבים", "שירשו", "את", "אביהם", "עובד", "כוכבים", "גר", "יכול", "לומר", "לעובד", "כוכבים", "טול", "אתה", "עבודת", "כוכבים", "ואני", "מעות", "טול", "אתה", "יין", "נסך", "ואני", "פירות", "משבאו", "לרשות", "גר", "אסור"]
def paragraph16 : List String := ["ואי", "סלקא", "דעתך", "דאורייתא", "כי", "לא", "באו", "לרשותו", "נמי", "כי", "שקיל", "חילופי", "עבודת", "כוכבים", "הוא", "דקא", "שקיל"]
def paragraph17 : List String := ["אלא", "מדרבנן", "גזירה", "הוא", "דעבוד", "רבנן", "שמא", "יחזור", "לסורו", "תניא", "נמי", "הכי", "במה", "דברים", "אמורים", "כשירשו", "אבל", "כשנשתתפו", "אסור"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev permitted (inheritance automatic received : Bool) := inheritance && !automatic && !received

theorem textualCase (r : Bool) :
    ((words.drop 26).take 4 = ["משבאו", "לרשות", "גר", "אסור"] ∧
     (words.drop 30).take 4 = ["ואי", "סלקא", "דעתך", "דאורייתא"]) ∧
    (permitted true true r ≠ permitted true false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i r : Bool) :
    ((words.drop 47).take 2 = ["אלא", "מדרבנן"] ∧
     (words.drop 59).take 7 = ["במה", "דברים", "אמורים", "כשירשו", "אבל", "כשנשתתפו", "אסור"]) ∧
    (permitted i false r = true ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

end Talmud.DivisionBeforeTheConvertTakesPossession
