import VerifiedTalmud.Catalog
/-! 42a:8. Both the stew pot and the pot are named before the common condition of removal while boiling. Fix removal and consider adding spices. The explanation requires the original cooking vessel and retained heat. Failure of this particular test does not establish general permission. -/
namespace Talmud.SpicesInTheRemovedPrimaryVessel
open Catalog

def words : List String := ["מתני׳", "האילפס", "והקדרה", "שהעבירן", "מרותחין", "לא", "יתן", "לתוכן", "תבלין"]

abbrev listed241 := (words.drop 1).take 2
abbrev objection241 (original boiling : Bool) := original && boiling

theorem textualCase  :
    ((words.drop 1).take 4 = ["האילפס", "והקדרה", "שהעבירן", "מרותחין"]) ∧
    (listed241 = ["האילפס","והקדרה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 3).take 6 = ["שהעבירן", "מרותחין", "לא", "יתן", "לתוכן", "תבלין"]) ∧
    (objection241 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SpicesInTheRemovedPrimaryVessel
