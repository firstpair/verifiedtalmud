import VerifiedTalmud.Catalog
/-! 83a:10. Needed itself. Asked. -/
namespace Talmud.SinOfferingRepeated
open Catalog

def words : List String := ["מה", "תלמוד", "לומר", "והשורף", "לגופיה", "איצטריך", "אלא", "מה", "ת\"ל", "חטאת", "חטאת"]

abbrev needed4481 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["והשורף", "לגופיה", "איצטריך"]) ∧
    (needed4481 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["אלא", "מה", "ת\"ל", "חטאת", "חטאת"]) ∧
    (needed4481 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingRepeated
