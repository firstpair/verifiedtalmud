import VerifiedTalmud.Catalog
/-! 48b:16. The flag says whether the marriage was consummated. She entered the canopy but was not consummated. -/
namespace Talmud.EnteredTheCanopyNotConsummated
open Catalog

def words : List String := ["מאי", "נשואה", "אילימא", "נשואה", "ממש", "היינו", "בתולה", "ולא", "בעולה", "אלא", "לאו", "שנכנסה", "לחופה", "ולא", "נבעלה"]

abbrev distinct2753 (consummated : Bool) : Bool := !consummated

theorem textualCase  :
    ((words.drop 0).take 9 = ["מאי", "נשואה", "אילימא", "נשואה", "ממש", "היינו", "בתולה", "ולא", "בעולה"]) ∧
    (distinct2753 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["אלא", "לאו", "שנכנסה", "לחופה", "ולא", "נבעלה"]) ∧
    (distinct2753 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnteredTheCanopyNotConsummated
