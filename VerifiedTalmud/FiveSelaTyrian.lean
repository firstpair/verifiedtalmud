import VerifiedTalmud.Catalog
/-! 49b:10. Five. Tyrian. -/
namespace Talmud.FiveSelaTyrian
open Catalog

def words : List String := ["מתני׳", "חמש", "סלעים", "של", "בן", "במנה", "צורי"]

abbrev selaim5145 : Nat := 5

theorem textualCase  :
    ((words.drop 1).take 4 = ["חמש", "סלעים", "של", "בן"]) ∧
    (selaim5145 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["במנה", "צורי"]) ∧
    (selaim5145 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSelaTyrian
