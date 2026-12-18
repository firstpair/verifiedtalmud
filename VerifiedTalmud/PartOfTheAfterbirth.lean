import VerifiedTalmud.Catalog
/-! 11b:1. The flag says whether only part emerged. A decree on part due to the whole. -/
namespace Talmud.PartOfTheAfterbirth
open Catalog

def words : List String := ["דיש", "מקצת", "שליא", "בלא", "ולד", "וגזירה", "מקצתה", "אטו", "כולה", "קמ\"ל"]

abbrev forbidden3070 (part : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["דיש", "מקצת", "שליא", "בלא", "ולד"]) ∧
    (forbidden3070 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["וגזירה", "מקצתה", "אטו", "כולה"]) ∧
    (forbidden3070 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartOfTheAfterbirth
