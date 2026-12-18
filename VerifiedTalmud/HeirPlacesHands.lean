import VerifiedTalmud.Catalog
/-! 2b:1. The end from the beginning; the flag says whether the person is the heir. The heir places his hands. -/
namespace Talmud.HeirPlacesHands
open Catalog

def words : List String := ["ויליף", "סוף", "הקדש", "מתחילת", "הקדש", "מה", "תחילת", "הקדש", "יורש", "מימר", "אף", "סוף", "הקדש", "יורש", "סומך"]

abbrev places2975 (heir : Bool) : Bool := heir

theorem textualCase  :
    ((words.drop 0).take 5 = ["ויליף", "סוף", "הקדש", "מתחילת", "הקדש"]) ∧
    (places2975 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 10 = ["מה", "תחילת", "הקדש", "יורש", "מימר", "אף", "סוף", "הקדש", "יורש", "סומך"]) ∧
    (places2975 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirPlacesHands
