import VerifiedTalmud.Catalog
/-! 8a:12. Taught. Their rivals. -/
namespace Talmud.BecauseOfRivals
open Catalog

def words : List String := ["והא", "קתני", "אין", "לי", "אלא", "הן", "משום", "צרותיהן"]

abbrev rivals4542 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["אין", "לי", "אלא", "הן"]) ∧
    (rivals4542 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["משום", "צרותיהן"]) ∧
    (rivals4542 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BecauseOfRivals
