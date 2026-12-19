import VerifiedTalmud.Catalog
/-! 170b:1. To clarify. I too. -/
namespace Talmud.ToClarifyToo
open Catalog

def words : List String := ["אמר", "אלא", "לברר", "א\"ל", "אנא", "נמי", "לברר", "קאמינא:"]

abbrev clarify4493 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אמר", "אלא", "לברר"]) ∧
    (clarify4493 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["א\"ל", "אנא", "נמי", "לברר", "קאמינא:"]) ∧
    (clarify4493 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToClarifyToo
