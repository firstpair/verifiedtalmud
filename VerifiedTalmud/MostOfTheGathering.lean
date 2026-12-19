import VerifiedTalmud.Catalog
/-! 7a:7. Gathering is required. Written. -/
namespace Talmud.MostOfTheGathering
open Catalog

def words : List String := ["ואימא", "מרחשון", "ומאי", "שביעי", "שביעי", "לאייר", "בעינא", "אסיף", "וליכא", "ואימא", "אלול", "ומאי", "שביעי", "שביעי", "לאדר", "בעינא", "רוב", "אסיף", "וליכא", "מידי", "רוב", "אסיף", "כתיב"]

abbrev month3615 : String := "Tishrei"

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואימא", "מרחשון"]) ∧
    (month3615 = "Tishrei") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["מידי", "רוב", "אסיף", "כתיב"]) ∧
    (month3615 = "Tishrei") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MostOfTheGathering
