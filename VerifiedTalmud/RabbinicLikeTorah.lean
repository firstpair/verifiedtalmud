import VerifiedTalmud.Catalog
/-! 31a:1. Asked. Like Torah. -/
namespace Talmud.RabbinicLikeTorah
open Catalog

def words : List String := ["חוצץ", "או", "אינו", "חוצץ", "אמר", "ליה", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון"]

abbrev interposes5447 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["חוצץ", "או", "אינו", "חוצץ"]) ∧
    (interposes5447 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון"]) ∧
    (interposes5447 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbinicLikeTorah
