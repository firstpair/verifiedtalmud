import VerifiedTalmud.Catalog
/-! 39b:7. For a warning status fixed before transfer, a reset differs from retention exactly when custody changes and the ox was previously warned. Assume no new incidents. On Sumakhos’s reading two custody decisions have the effect of their disjunction. -/
namespace Talmud.SumakhosCustodyAndStatus
open Catalog

def words : List String := ["וסיפא", "במאי", "קמיפלגי", "רשות", "משנה", "איכא", "בינייהו", "סומכוס", "סבר", "רשות", "משנה", "ור'", "יוסי", "סבר", "רשות", "אינה", "משנה"]

def warned (sage : Person) (prior changed : Bool) := prior && !(changed && decide (sage = «sumkhos»))

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 7).take 1 = ["סומכוס"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase (prior changed : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 4 = ["סומכוס", "סבר", "רשות", "משנה"] ∧
     (words.drop 12).take 5 = ["יוסי", "סבר", "רשות", "אינה", "משנה"]) ∧
    (warned «sumkhos» prior changed ≠ warned «rabbi-yose-b-chalafta» prior changed ↔ prior = true ∧ changed = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> cases changed <;> decide

theorem consequence (p a b : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 4 = ["רשות", "משנה", "איכא", "בינייהו"] ∧
     (words.drop 14).take 3 = ["רשות", "אינה", "משנה"]) ∧
    (warned «sumkhos» (warned «sumkhos» p a) b = warned «sumkhos» p (a || b)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases b <;> decide

end Talmud.SumakhosCustodyAndStatus
