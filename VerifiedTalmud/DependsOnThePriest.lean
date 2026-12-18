import VerifiedTalmud.Catalog
/-! 7b:1. The flags say whether one follows that view and whether the leper is pure. The priest must declare in either case. -/
namespace Talmud.DependsOnThePriest
open Catalog

def words : List String := ["בהסגר", "שני", "מר", "סבר", "בכהן", "תליא", "מילתא", "אי", "טהור", "אמר", "ליה", "טהור", "ואי", "טמא", "שתיק", "ומר", "סבר", "(ויקרא", "יג,", "נט)", "לטהרו", "או", "לטמאו", "כתיב"]

abbrev declared2638 (meir pure : Bool) : Bool := meir && pure || !meir

theorem textualCase  :
    ((words.drop 2).take 13 = ["מר", "סבר", "בכהן", "תליא", "מילתא", "אי", "טהור", "אמר", "ליה", "טהור", "ואי", "טמא", "שתיק"]) ∧
    (declared2638 true true = true ∧ declared2638 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 9 = ["ומר", "סבר", "(ויקרא", "יג,", "נט)", "לטהרו", "או", "לטמאו", "כתיב"]) ∧
    (declared2638 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DependsOnThePriest
