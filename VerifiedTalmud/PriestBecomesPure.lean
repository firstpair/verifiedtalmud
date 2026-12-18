import VerifiedTalmud.Catalog
/-! 2b:1. The flag says whether the reading is the sun beginning to set. The man is purified. -/
namespace Talmud.PriestBecomesPure
open Catalog

def words : List String := ["דילמא", "ביאת", "אורו", "הוא", "ומאי", "וטהר", "טהר", "גברא"]

abbrev meaning2739 (sunset : Bool) : String := if sunset then "priest pure" else "day pure"

theorem textualCase  :
    ((words.drop 0).take 4 = ["דילמא", "ביאת", "אורו", "הוא"]) ∧
    (meaning2739 true = "priest pure") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ומאי", "וטהר", "טהר", "גברא"]) ∧
    (meaning2739 true = "priest pure") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestBecomesPure
