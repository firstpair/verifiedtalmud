import VerifiedTalmud.Catalog
/-! 20a:1. Under the proposed reconciliation his own teaching permits the act even initially. The second flag distinguishes prospective permission from retrospective validity. The aligned explanation assigns the stricter initial hearing requirement to the teacher’s view reported by Rabbi Yehuda. Both accept the completed act in this comparison. -/
namespace Talmud.OwnTeachingAndTheTeachersView
open Catalog

def words : List String := ["לעולם", "ר'", "יהודה", "ואפי'", "לכתחילה", "ולא", "קשיא", "הא", "דידיה", "הא", "דרביה"]

abbrev accepted698 (own prior : Bool) := own || !prior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["לעולם", "ר'", "יהודה", "ואפי'", "לכתחילה"]) ∧
    (accepted698 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["הא", "דידיה", "הא", "דרביה"]) ∧
    (accepted698 true p ≠ accepted698 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OwnTeachingAndTheTeachersView
