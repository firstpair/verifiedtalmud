import VerifiedTalmud.Catalog
/-! 9a:1. Coordinates denote naziriteship, an offering, and an oath as alternative applications. Compare only the three formulas cited. For the virtuous the gift formula restores the first two but leaves the oath absent. -/
namespace Talmud.VowsOfTheWickedAndGiftsOfTheVirtuous
open Catalog

def words : List String := ["מתני׳", "כנדרי", "רשעים", "נדר", "בנזיר", "ובקרבן", "ובשבועה.", "כנדרי", "כשרים", "לא", "אמר", "כלום", "כנדבותם", "נדר", "בנזיר", "ובקרבן"]

abbrev forms (virtuous gift : Bool) := (!virtuous || gift,!virtuous || gift,!virtuous)

theorem textualCase  :
    ((words.drop 1).take 6 = ["כנדרי", "רשעים", "נדר", "בנזיר", "ובקרבן", "ובשבועה."] ∧
     (words.drop 7).take 5 = ["כנדרי", "כשרים", "לא", "אמר", "כלום"]) ∧
    (forms false false = (true,true,true) ∧ forms true false = (false,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 9 = ["כנדרי", "כשרים", "לא", "אמר", "כלום", "כנדבותם", "נדר", "בנזיר", "ובקרבן"]) ∧
    (forms true true = (true,true,false) ∧ forms true true ≠ forms false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowsOfTheWickedAndGiftsOfTheVirtuous
