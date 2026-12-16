import VerifiedTalmud.Catalog
/-! 39a:8. Abstract the two possible orders as retaining or exchanging the lots. The right-hand outcome changes with the order for either initial placement. Exactly one of the two possible orders does so. The model assumes the draw is concealed and makes no claim about physical probabilities. -/
namespace Talmud.TheTwoPossibleOrdersOfTheLots
open Catalog

def words : List String := ["גמ׳", "למה", "לי", "טרף", "בקלפי", "כי", "היכי", "דלא", "ניכוין", "ולישקול"]

abbrev right337 (firstIsDivine swapped : Bool) := xor firstIsDivine swapped

theorem textualCase (a : Bool) :
    ((words.drop 1).take 4 = ["למה", "לי", "טרף", "בקלפי"]) ∧
    (right337 a true ≠ right337 a false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 5).take 5 = ["כי", "היכי", "דלא", "ניכוין", "ולישקול"]) ∧
    (([true,false].filter (fun s => right337 a s)).length = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoPossibleOrdersOfTheLots
