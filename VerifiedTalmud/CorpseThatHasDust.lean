import VerifiedTalmud.Catalog
/-! 51a:1. The flags say whether buried naked and in stone. No. -/
namespace Talmud.CorpseThatHasDust
open Catalog

def words : List String := ["ת\"ר", "איזהו", "מת", "שיש", "לו", "רקב", "מת", "שנקבר", "ערום", "בארון", "של", "שיש", "או", "על", "גבי", "רצפה", "של", "אבנים", "זהו", "מת", "שיש", "לו", "רקב", "נקבר", "בכסותו", "בארון", "של", "עץ", "או", "על", "גבי", "רצפה", "של", "לבנים", "זהו", "מת", "שאין", "לו", "רקב"]

abbrev dust3015 (naked stone : Bool) : Bool := naked && stone

theorem textualCase  :
    ((words.drop 6).take 17 = ["מת", "שנקבר", "ערום", "בארון", "של", "שיש", "או", "על", "גבי", "רצפה", "של", "אבנים", "זהו", "מת", "שיש", "לו", "רקב"]) ∧
    (dust3015 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["נקבר", "בכסותו", "בארון", "של", "עץ"]) ∧
    (dust3015 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorpseThatHasDust
