import VerifiedTalmud.Catalog
/-! 13a:14. The first flag marks the reading of “gathering” as harvest, the second that “when you gather from your threshing floor and your winepress” (Deuteronomy 16:13) speaks of their waste. Both together make the objection. The waste of the threshing floor and the winepress, so gathering is not harvest. Rabbi Ḥanina (objector 1) is taken as rabbi-chanina-b-chama. -/
namespace Talmud.GatheringOrHarvestInTheVerse
open Catalog

def words : List String := ["מתקיף", "לה", "רבי", "חנינא", "ומי", "מצית", "אמרת", "דהאי", "אסיף", "קציר", "הוא", "והכתיב", "(דברים", "טז,", "יג)", "באספך", "מגרנך", "ומיקבך", "ואמר", "מר", "בפסולת", "גורן", "ויקב", "הכתוב", "מדבר"]

abbrev challenged (readsHarvest verseSpeaksOfWaste : Bool) : Bool := readsHarvest && verseSpeaksOfWaste
abbrev objector (p : Person) : Nat := if p = «rabbi-chanina-b-chama» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "חנינא"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 7 = ["ומי", "מצית", "אמרת", "דהאי", "אסיף", "קציר", "הוא"]) ∧
    (challenged h w = true ↔ (h = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 5 = ["בפסולת", "גורן", "ויקב", "הכתוב", "מדבר"]) ∧
    (objector «rabbi-chanina-b-chama» = 1 ∧ challenged true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GatheringOrHarvestInTheVerse
