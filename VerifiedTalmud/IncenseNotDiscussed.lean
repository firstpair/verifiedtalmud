import VerifiedTalmud.Catalog
/-! 61a:1. The flag says whether the detail concerns the incense. It does not, so no proof follows about renewing the incense. -/
namespace Talmud.IncenseNotDiscussed
open Catalog

def words : List String := ["בקטורת", "לא", "קא", "מיירי"]

abbrev mentioned2395 (incense : Bool) : Bool := !incense

theorem textualCase  :
    ((words.drop 0).take 1 = ["בקטורת"]) ∧
    (mentioned2395 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["לא", "קא", "מיירי"]) ∧
    (mentioned2395 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseNotDiscussed
