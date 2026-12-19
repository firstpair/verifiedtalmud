import VerifiedTalmud.Catalog
/-! 9b:1. Yes. Ninth and tenth. -/
namespace Talmud.AsIfFastedNinthAndTenth
open Catalog

def words : List String := ["כאילו", "התענה", "תשיעי", "ועשירי"]

abbrev days5290 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["כאילו"]) ∧
    (days5290 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["התענה", "תשיעי", "ועשירי"]) ∧
    (days5290 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsIfFastedNinthAndTenth
