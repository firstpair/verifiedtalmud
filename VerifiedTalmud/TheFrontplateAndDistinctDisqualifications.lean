import VerifiedTalmud.Catalog
/-! 82a:16. Track only ritual impurity and departure from the permitted area. Clear the first defect and preserve the second. Treat the defects independently. This consequence is conditional on that model of simultaneous defects. -/
namespace Talmud.TheFrontplateAndDistinctDisqualifications
open Catalog

def words : List String := ["כל", "הדמים", "פסולין", "שנתנו", "ע\"ג", "המזבח", "לא", "הרצה", "הציץ", "אלא", "על", "הטמא", "שהציץ", "מרצה", "על", "הטמא", "ואינו", "מרצה", "על", "היוצא:"]

abbrev uncured69 (impure outside : Bool) := (impure && false, outside)

theorem textualCase (i o : Bool) :
    ((words.drop 6).take 6 = ["לא", "הרצה", "הציץ", "אלא", "על", "הטמא"] ∧
     (words.drop 12).take 8 = ["שהציץ", "מרצה", "על", "הטמא", "ואינו", "מרצה", "על", "היוצא:"]) ∧
    (uncured69 i o = (false,false) ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (i : Bool) :
    ((words.drop 12).take 8 = ["שהציץ", "מרצה", "על", "הטמא", "ואינו", "מרצה", "על", "היוצא:"]) ∧
    (uncured69 i true = (false,true) ∧ uncured69 true true = uncured69 false true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheFrontplateAndDistinctDisqualifications
