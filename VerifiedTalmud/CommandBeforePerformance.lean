import VerifiedTalmud.Catalog
/-! 2b:1. The argument compares the placement of the command in the text relative to the action. Both relevant passages place it before performance. The cited verse reports performance first. With the source position fixed, only a matching order passes this comparison. -/
namespace Talmud.CommandBeforePerformance
open Catalog

def words : List String := ["ואימא", "צוה", "[צוה]", "דיום", "הכפורים", "דכתיב", "(ויקרא", "טז,", "לד)", "ויעש", "כאשר", "צוה", "ה'", "את", "משה", "דנין", "צוה", "דלפני", "עשיה", "מצוה", "דלפני", "עשיה", "ואין", "דנין", "צוה", "דלאחר", "עשיה", "מצוה", "דלפני", "עשיה"]

abbrev comparable313 (sourceBefore targetBefore : Bool) := sourceBefore == targetBefore

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 14).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 9).take 6 = ["ויעש", "כאשר", "צוה", "ה'", "את", "משה"] ∧
     (words.drop 15).take 7 = ["דנין", "צוה", "דלפני", "עשיה", "מצוה", "דלפני", "עשיה"]) ∧
    (comparable313 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 22).take 8 = ["ואין", "דנין", "צוה", "דלאחר", "עשיה", "מצוה", "דלפני", "עשיה"]) ∧
    (comparable313 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CommandBeforePerformance
