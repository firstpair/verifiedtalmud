import VerifiedTalmud.Catalog
/-! 12a:5. Compare the parallel clauses distinguishing material from the threshing floor and winepress from the produce itself. Hold other qualifications fixed. Use the aligned reading of waste products as the material from each source. -/
namespace Talmud.AshisTwoHarvestDistinctions
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מגרנך", "ולא", "גורן", "עצמו", "מיקבך", "ולא", "יקב", "עצמו"]

abbrev pairs := [(words.drop 3).take 4, words.drop 7]
abbrev admissible (fromFloor fromPress produceItself : Bool) := (fromFloor || fromPress) && !produceItself

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["מגרנך", "ולא", "גורן", "עצמו"] ∧
     (words.drop 7).take 4 = ["מיקבך", "ולא", "יקב", "עצמו"]) ∧
    (pairs = [["מגרנך","ולא","גורן","עצמו"],["מיקבך","ולא","יקב","עצמו"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["מיקבך", "ולא", "יקב", "עצמו"]) ∧
    (admissible true false p = admissible false true p ∧ admissible false true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AshisTwoHarvestDistinctions
