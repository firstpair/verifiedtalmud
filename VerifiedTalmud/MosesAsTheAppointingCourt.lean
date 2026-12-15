import VerifiedTalmud.Catalog
/-! 16b:9. The precedent is Moses establishing lesser courts. The pair records the appointing authority and the size of the court he represents. The comparison assigns Moses the authority of seventy-one. It gives no new count for the members of a lesser court. -/
namespace Talmud.MosesAsTheAppointingCourt
open Catalog

def words : List String := ["ואין", "עושין", "סנהדראות", "כו':", "מנא", "לן", "כדאשכחן", "במשה", "דאוקי", "סנהדראות", "ומשה", "במקום", "שבעים", "וחד", "קאי"]

abbrev authority : Person × Nat := («moses»,71)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 1 = ["במשה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 6).take 4 = ["כדאשכחן", "במשה", "דאוקי", "סנהדראות"]) ∧
    (authority.1 = «moses») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 10).take 5 = ["ומשה", "במקום", "שבעים", "וחד", "קאי"]) ∧
    (authority.2 = 70 + 1 ∧ authority.2 ≠ 70) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAsTheAppointingCourt
