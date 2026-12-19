import VerifiedTalmud.Catalog
/-! 65a:10. Quick. Because of speed. -/
namespace Talmud.PriestsAreQuick
open Catalog

def words : List String := ["מנא", "ידע", "כהנים", "זריזין", "הן", "אי", "זריזין", "אמאי", "משתפיך", "אגב", "זריזותייהו", "דעבדי", "משתפיך"]

abbrev spills5172 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 3 = ["כהנים", "זריזין", "הן"]) ∧
    (spills5172 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["אגב", "זריזותייהו", "דעבדי", "משתפיך"]) ∧
    (spills5172 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsAreQuick
