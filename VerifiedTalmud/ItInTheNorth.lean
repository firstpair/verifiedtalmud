import VerifiedTalmud.Catalog
/-! 48b:12. Who: 0 the offering, 1 the slaughterer. Need not stand there. -/
namespace Talmud.ItInTheNorth
open Catalog

def words : List String := ["ואלא", "אותו", "בצפון", "ואין", "שוחט", "בצפון"]

abbrev north2649 (who : Nat) : Bool := who == 0

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואלא", "אותו", "בצפון"]) ∧
    (north2649 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ואין", "שוחט", "בצפון"]) ∧
    (north2649 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItInTheNorth
