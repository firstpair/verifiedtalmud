import VerifiedTalmud.Catalog
/-! 76a:5. Model only the inference advanced by the objection. Each flag marks attribution to Rabbi Shimon. A countermodel tests the scope of the stated inference without adopting it as the final answer. -/
namespace Talmud.ShimonAndTheOpeningClause
open Catalog

def words : List String := ["הא", "מדסיפא", "ר\"ש", "הוי", "רישא", "לאו", "ר\"ש"]

abbrev objection (first last : Bool) := last = true → first = false

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (first : Bool) (h : objection first true) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["הא", "מדסיפא", "ר\"ש"]) ∧
    (first = false) := by
  refine ⟨by decide, ?_⟩
  exact h rfl

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["הוי", "רישא", "לאו", "ר\"ש"]) ∧
    (objection true false ∧ ¬ objection true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonAndTheOpeningClause
