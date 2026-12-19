import VerifiedTalmud.Catalog
/-! 18a:8. Asked. Zealous. -/
namespace Talmud.PriestsAreZealous
open Catalog

def words : List String := ["ולד", "הטומאה", "היכי", "משכחת", "לה", "גבי", "כהנים", "כהנים", "זריזין", "הם"]

abbrev zealous4183 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ולד", "הטומאה", "היכי", "משכחת", "לה", "גבי", "כהנים"]) ∧
    (zealous4183 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["כהנים", "זריזין", "הם"]) ∧
    (zealous4183 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsAreZealous
