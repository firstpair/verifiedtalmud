import VerifiedTalmud.Catalog
/-! 60b:1. These concern priests who drank wine, the lamps and the red heifer. The count is local to this continuation. The final pair places the lamps immediately before the red heifer. -/
namespace Talmud.TheLastThreeSectionsForTheTabernacle
open Catalog

def words : List String := ["ופרשת", "שתויי", "יין", "ופרשת", "נרות", "ופרשת", "פרה", "אדומה"]

abbrev sequence420 := ["wine","lamps","red heifer"]

theorem textualCase  :
    ((words.drop 0).take 8 = ["ופרשת", "שתויי", "יין", "ופרשת", "נרות", "ופרשת", "פרה", "אדומה"]) ∧
    (sequence420.length = 3 ∧ sequence420.head? = some "wine") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["ופרשת", "נרות", "ופרשת", "פרה", "אדומה"]) ∧
    (sequence420.drop 1 = ["lamps","red heifer"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLastThreeSectionsForTheTabernacle
