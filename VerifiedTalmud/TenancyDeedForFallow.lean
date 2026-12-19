import VerifiedTalmud.Catalog
/-! 168a:8. Not written. Fallow. -/
namespace Talmud.TenancyDeedForFallow
open Catalog

def words : List String := ["אין", "כותבין", "שטר", "אריסות", "וקבלנות", "וכו':", "פשיטא", "לא", "צריכא", "בבורה:"]

abbrev needed5135 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אין", "כותבין", "שטר", "אריסות", "וקבלנות"]) ∧
    (needed5135 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["לא", "צריכא", "בבורה:"]) ∧
    (needed5135 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenancyDeedForFallow
