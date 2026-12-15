import VerifiedTalmud.Catalog
/-! 13b:12. For the transaction under discussion use payment as the effective act in both clauses. Compare the verb attached to each clause in the explanation for its inclusion. -/
namespace Talmud.WhyTheSecondClauseMentionsPulling
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מדרישא", "משיכה", "אינה", "קונה", "סיפא", "נמי", "משיכה", "אינה", "קונה", "ואיידי", "דתנא", "רישא", "משך", "תנא", "סיפא", "נמי", "משך"]

abbrev acquisition (paid _pulled : Bool) := paid
abbrev symmetry := words.drop 12

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 12 = ["רב", "אשי", "אמר", "מדרישא", "משיכה", "אינה", "קונה", "סיפא", "נמי", "משיכה", "אינה", "קונה"]) ∧
    (acquisition p true = acquisition p false ∧ acquisition false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 8 = ["ואיידי", "דתנא", "רישא", "משך", "תנא", "סיפא", "נמי", "משך"]) ∧
    (symmetry[3]? = some "משך" ∧ symmetry[7]? = some "משך") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheSecondClauseMentionsPulling
