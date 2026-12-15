import VerifiedTalmud.Catalog
/-! 53b:14. The aligned account supplies the loss of the mother’s contract. Compare dependence on the contract with a possible independent claim by the daughter. Exhibit opposite outcomes under the two assumptions. Neither is asserted as the ruling. -/
namespace Talmud.TheDaughterAndTheMothersPenalty
open Catalog

def words : List String := ["בעי", "רבי", "אלעזר", "בת", "שניה", "יש", "לה", "מזונות", "או", "אין", "לה", "מזונות"]

abbrev support (motherHasContract independentClaim : Bool) := motherHasContract || independentClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (independent : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 12 = ["בעי", "רבי", "אלעזר", "בת", "שניה", "יש", "לה", "מזונות", "או", "אין", "לה", "מזונות"]) ∧
    (support false independent = true ↔ independent = true) := by
  refine ⟨by decide, ?_⟩
  cases independent <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 7 = ["יש", "לה", "מזונות", "או", "אין", "לה", "מזונות"]) ∧
    (support false true = true ∧ support false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDaughterAndTheMothersPenalty
