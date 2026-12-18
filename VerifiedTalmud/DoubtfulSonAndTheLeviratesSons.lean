import VerifiedTalmud.Catalog
/-! 37b:13. The number counts the shares of the estate; as the deceased’s son he takes it whole. As their brother he takes one share among them; with three brothers the estate splits four ways. -/
namespace Talmud.DoubtfulSonAndTheLeviratesSons
open Catalog

def words : List String := ["ספק", "ובני", "יבם", "שבאו", "לחלוק", "בנכסי", "מיתנא", "ספק", "אמר", "ההוא", "גברא", "בר", "מיתנא", "הוא", "ונכסי", "דידי", "הוא", "בני", "יבם", "אמרי", "את", "אחינו", "את", "ומנתא", "הוא", "דאית", "לך", "בהדן"]

abbrev shares2388 (doubtfulView : Bool) (brothers : Nat) : Nat := if doubtfulView then 1 else brothers + 1

theorem textualCase  :
    ((words.drop 7).take 10 = ["ספק", "אמר", "ההוא", "גברא", "בר", "מיתנא", "הוא", "ונכסי", "דידי", "הוא"]) ∧
    (shares2388 true 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["את", "אחינו", "את", "ומנתא", "הוא", "דאית", "לך", "בהדן"]) ∧
    (shares2388 false 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtfulSonAndTheLeviratesSons
