import VerifiedTalmud.Catalog
/-! 5a:1. The flag says whether it is digging. No. -/
namespace Talmud.ScrapeNotDig
open Catalog

def words : List String := ["קילקולי", "המים", "שברה\"ר", "וכו':", "חטיטה", "אין", "חפירה", "לא"]

abbrev allowed3574 (digging : Bool) : Bool := !digging

theorem textualCase  :
    ((words.drop 4).take 2 = ["חטיטה", "אין"]) ∧
    (allowed3574 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["חפירה", "לא"]) ∧
    (allowed3574 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrapeNotDig
