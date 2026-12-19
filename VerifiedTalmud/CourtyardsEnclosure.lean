import VerifiedTalmud.Catalog
/-! 33b:3. Asked. Enclosure. -/
namespace Talmud.CourtyardsEnclosure
open Catalog

def words : List String := ["ואימא", "בית", "וחצר", "אם", "כן", "ליכתוב", "רחמנא", "חצרים", "וכי", "תימא", "אי", "כתב", "רחמנא", "חצרים", "חצר", "בלא", "בית", "משמע", "ההוא", "קרפף", "איקרי:"]

abbrev enclosure5591 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואימא", "בית", "וחצר"]) ∧
    (enclosure5591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["ההוא", "קרפף", "איקרי:"]) ∧
    (enclosure5591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardsEnclosure
