import VerifiedTalmud.Catalog
import VerifiedTalmud.TheMissingRenterException
/-! 45a:12. Read the question with 45b:1. Under reduced safeguarding the unpaid bailee is named. Treating the renter the same way adds precisely the missing exception. Compare only the exception list for these two bailees. Agreement does not answer the further question about ransom. -/
namespace Talmud.MeirAndTheOmittedRenter
open Catalog

def words : List String := ["אמרי", "כמאן", "אי", "כרבי", "מאיר"]

abbrev explicit1433 := Talmud.TheMissingRenterException.named496
abbrev predicts1433 := Talmud.TheMissingRenterException.expected496

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["אמרי", "כמאן", "אי", "כרבי", "מאיר"]) ∧
    ((predicts1433 true r = true ∧ explicit1433 r = false) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["אי", "כרבי", "מאיר"]) ∧
    ((predicts1433 u false = explicit1433 false ∧ predicts1433 u true = explicit1433 true) ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MeirAndTheOmittedRenter
