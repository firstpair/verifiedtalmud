import VerifiedTalmud.Catalog
/-! 115a:1. The two concerns are cancellation and treatment as movable property with the heirs. Test satisfaction of both purposes together. Treat the risks separately to expose the independent contribution of the first clause. -/
namespace Talmud.TheTwoReasonsForTakingCollateralAgain
open Catalog

def words : List String := ["למה", "חוזרין", "וממשכנין", "שלא", "תהא", "שביעית", "משמטתו", "ולא", "יעשה", "מטלטלין", "אצל", "בניו"]

abbrev protected104 (released inheritedAsMovables : Bool) := !released && !inheritedAsMovables

theorem textualCase (m : Bool) :
    ((words.drop 0).take 7 = ["למה", "חוזרין", "וממשכנין", "שלא", "תהא", "שביעית", "משמטתו"] ∧
     (words.drop 7).take 5 = ["ולא", "יעשה", "מטלטלין", "אצל", "בניו"]) ∧
    (protected104 false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    ((words.drop 3).take 9 = ["שלא", "תהא", "שביעית", "משמטתו", "ולא", "יעשה", "מטלטלין", "אצל", "בניו"]) ∧
    (protected104 r false = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheTwoReasonsForTakingCollateralAgain
