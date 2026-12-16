import VerifiedTalmud.Catalog
/-! 25a:8. Reading the noun in the singular removes the plural ending on which the proposed inference about the count of piles depends. The reply returns to the plural form. The two proposed marks differ and the exchange ends by restoring the opening noun. -/
namespace Talmud.PilesOrAPileAndTheIdentifyingMark
open Catalog

def words : List String := ["צבורי", "פירות", "וצבורי", "מעות:", "שמעת", "מינה", "מנין", "הוי", "סימן", "תני", "צבור", "פירות", "שמעת", "מינה", "מקום", "הוי", "סימן", "תני", "צבורי", "פירות:"]

abbrev marks119 := (words[6]!,words[14]!)

theorem textualCase  :
    ((words.drop 0).take 4 = ["צבורי", "פירות", "וצבורי", "מעות:"] ∧
     (words.drop 4).take 5 = ["שמעת", "מינה", "מנין", "הוי", "סימן"] ∧
     (words.drop 9).take 3 = ["תני", "צבור", "פירות"]) ∧
    (words[0]!.toList = words[10]!.toList ++ ['י'] ∧ marks119.1 = "מנין") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["שמעת", "מינה", "מקום", "הוי", "סימן"] ∧
     (words.drop 17).take 3 = ["תני", "צבורי", "פירות:"]) ∧
    (marks119.2 = "מקום" ∧ marks119.1 ≠ marks119.2 ∧ words[18]? = words[0]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PilesOrAPileAndTheIdentifyingMark
