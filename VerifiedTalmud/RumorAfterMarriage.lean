import VerifiedTalmud.Catalog
/-! 92a:1. No concern. No. -/
namespace Talmud.RumorAfterMarriage
open Catalog

def words : List String := ["כל", "קלא", "דבתר", "נשואין", "לא", "חיישינן", "מהו", "דתימא", "הואיל", "ואתאי", "לבי", "דינא", "ושרינן", "כקלא", "דקמי", "נשואין", "דמי", "ותיתסר", "קמ\"ל:"]

abbrev concern4006 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["כל", "קלא", "דבתר", "נשואין", "לא", "חיישינן"]) ∧
    (concern4006 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 2 = ["ותיתסר", "קמ\"ל:"]) ∧
    (concern4006 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumorAfterMarriage
