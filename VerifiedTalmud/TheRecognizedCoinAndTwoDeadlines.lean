import VerifiedTalmud.Catalog
/-! 52b:7. The ordinary limit in a city allows time to show the coin to a money changer. The question contrasts this with accepting a recognized coin even after twelve months. The village benchmark is Shabbat eve. Neither formulation uses twelve months as its ordinary benchmark. The line poses the difficulty. -/
namespace Talmud.TheRecognizedCoinAndTwoDeadlines
open Catalog

def words : List String := ["ואם", "היה", "מכירה", "אפי'", "לאחר", "שנים", "עשר", "חדש", "כו':", "היכא", "אי", "בכרכין", "הא", "אמרת", "עד", "שיראה", "לשולחני", "אי", "בכפרים", "הא", "אמרת", "עד", "ערבי", "שבתות"]

abbrev limit (city : Bool) := if city then "money changer" else "Shabbat eve"

theorem textualCase  :
    ((words.drop 10).take 7 = ["אי", "בכרכין", "הא", "אמרת", "עד", "שיראה", "לשולחני"]) ∧
    (limit true = "money changer") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["אי", "בכפרים", "הא", "אמרת", "עד", "ערבי", "שבתות"]) ∧
    (limit false = "Shabbat eve" ∧ limit false ≠ limit true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRecognizedCoinAndTwoDeadlines
