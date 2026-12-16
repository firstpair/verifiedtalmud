import VerifiedTalmud.Catalog
/-! 22a:1. The neighbors might infer wrongdoing by the daughter. Assuming the reaction was unforeseen, it matters to this opening only if knowledge would have changed the mother’s choice. The speaker introduced on 21b is Rabbi Yoḥanan. The mother says she would not have vowed. This test isolates the previously unconsidered consequence in his question. -/
namespace Talmud.TheNeighborsAndTheDaughtersReputation
open Catalog

def words : List String := ["אילו", "לא", "חמאת", "בה", "אימה", "מילין", "דעזיבה", "בכדי", "לא", "אדרתה", "מי", "אדרתה", "אמרה", "ליה", "לא", "ושרייה"]

abbrev opening748 (knew wouldVow : Bool) := !knew && !wouldVow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["ושרייה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 10 = ["אילו", "לא", "חמאת", "בה", "אימה", "מילין", "דעזיבה", "בכדי", "לא", "אדרתה"]) ∧
    (opening748 false v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["מי", "אדרתה", "אמרה", "ליה", "לא", "ושרייה"]) ∧
    (opening748 k false ≠ opening748 k true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheNeighborsAndTheDaughtersReputation
