import VerifiedTalmud.Catalog
/-! 32a:1–2. Released. Yes. -/
namespace Talmud.PartlyReleased
open Catalog

def paragraph1 : List String := ["ומקצתו", "חלוץ"]
def paragraph2 : List String := ["ויאמרו", "אי", "דמייבם", "והדר", "חליץ", "הכי", "נמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev also4413 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומקצתו", "חלוץ"]) ∧
    (also4413 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["אי", "דמייבם", "והדר", "חליץ", "הכי", "נמי"]) ∧
    (also4413 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartlyReleased
