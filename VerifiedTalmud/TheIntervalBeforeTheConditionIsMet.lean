import VerifiedTalmud.Catalog
/-! 74a:1. Rabbi Yehuda retains ordinary marital treatment while the condition is pending. The second field records whether the specific priestly duty is in scope if she dies first. The third field captures the explicit exception to the generalization for the conditional divorce described on 73b. -/
namespace Talmud.TheIntervalBeforeTheConditionIsMet
open Catalog

def words : List String := ["ומטמא", "לה", "כללו", "של", "דבר", "הרי", "היא", "כאשתו", "לכל", "דבר", "אלא", "שאינה", "צריכה", "הימנו", "גט", "שני", "דברי", "ר'", "יהודה"]

abbrev interval616 (priest : Bool) := (true,priest,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["ומטמא", "לה"] ∧
     (words.drop 5).take 5 = ["הרי", "היא", "כאשתו", "לכל", "דבר"]) ∧
    ((interval616 p).1 = true ∧ (interval616 p).2.1 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["אלא", "שאינה", "צריכה", "הימנו", "גט", "שני", "דברי", "ר'", "יהודה"]) ∧
    ((interval616 p).1 ≠ (interval616 p).2.2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheIntervalBeforeTheConditionIsMet
