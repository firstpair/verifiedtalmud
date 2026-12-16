import VerifiedTalmud.Catalog
/-! 27a:1. For the example on 26b the raw food can be chewed but is inedible partway through cooking. The proposed example returns to its initial fitness when fully cooked. This records the argument before its evaluation. -/
namespace Talmud.FitnessAfterCooking
open Catalog

def words : List String := ["גמר", "בשולייהו", "חזו", "להו"]

abbrev edible529 (started finished : Bool) := !started || finished

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמר", "בשולייהו"]) ∧
    (edible529 false false = true ∧ edible529 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["חזו", "להו"]) ∧
    (edible529 true true = edible529 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitnessAfterCooking
