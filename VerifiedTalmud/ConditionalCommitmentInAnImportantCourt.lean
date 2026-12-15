import VerifiedTalmud.Catalog
/-! 27b:7–8. Hold the express conditional undertaking and the court acquisition fixed. Apply the stated concluding rule to failure to perform. Separate the act of acquisition from the standing of the court. -/
namespace Talmud.ConditionalCommitmentInAnImportantCourt
open Catalog

def paragraph7 : List String := ["שאני", "הכא", "דאמר", "לבטלן", "זכותיה"]
def paragraph8 : List String := ["והלכתא", "אסמכתא", "קניא", "והוא", "דלא", "אניס", "והוא", "דקנו", "מיניה", "בבית", "דין", "חשוב:"]

def words : List String := paragraph7 ++ paragraph8
abbrev binds (prevented acquisition important : Bool) := !prevented && acquisition && important

theorem textualCase (p : Bool) :
    ((words.drop 0).take 5 = ["שאני", "הכא", "דאמר", "לבטלן", "זכותיה"] ∧
     (words.drop 5).take 6 = ["והלכתא", "אסמכתא", "קניא", "והוא", "דלא", "אניס"]) ∧
    (binds p true true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a i : Bool) :
    ((words.drop 11).take 6 = ["והוא", "דקנו", "מיניה", "בבית", "דין", "חשוב:"]) ∧
    (binds false a i = false ↔ a = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.ConditionalCommitmentInAnImportantCourt
