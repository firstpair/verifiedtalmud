import VerifiedTalmud.Catalog
/-! 23b:13–14. First flag: most of it was sown with seed crops; second: most of it was planted with trees. A sown majority makes it a garden, where carrying is forbidden. Trees leave it a courtyard, since people plant trees in courtyards, so carrying remains permitted. -/
namespace Talmud.SownOrPlantedEnclosure
open Catalog

def paragraph13 : List String := ["קרפף", "שהוא", "יותר", "מבית", "סאתים", "שהוקף", "לדירה", "נזרע", "רובו", "הרי", "הוא", "כגינה", "ואסור"]
def paragraph14 : List String := ["נטע", "רובו", "הרי", "הוא", "כחצר", "ומותר"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayCarry (sownMajority plantedMajority : Bool) : Bool := !sownMajority || plantedMajority

theorem textualCase (p : Bool) :
    ((words.drop 7).take 6 = ["נזרע", "רובו", "הרי", "הוא", "כגינה", "ואסור"]) ∧
    (mayCarry true false = false ∧ mayCarry false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 6 = ["נטע", "רובו", "הרי", "הוא", "כחצר", "ומותר"]) ∧
    (mayCarry s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SownOrPlantedEnclosure
