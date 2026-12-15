import VerifiedTalmud.Catalog
/-! 12b:8. Each flag represents a completed act for the indicated purpose. Either preparation supplies the example. The inference uses the children’s acts. It leaves unmentioned preparations outside the model. -/
namespace Talmud.ChildrensActsInPreparingShells
open Catalog

def words : List String := ["דתנן", "האלון", "והרמון", "והאגוז", "שחקקום", "תינוקות", "למוד", "בהן", "עפר", "או", "שהתקינום", "לכף", "מאזנים", "טמאין", "מפני", "שיש", "להן", "מעשה"]

abbrev prepared79 (measure scale : Bool) := measure || scale

theorem textualCase (m : Bool) :
    ((words.drop 4).take 5 = ["שחקקום", "תינוקות", "למוד", "בהן", "עפר"] ∧
     (words.drop 9).take 4 = ["או", "שהתקינום", "לכף", "מאזנים"]) ∧
    (prepared79 m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 9).take 9 = ["או", "שהתקינום", "לכף", "מאזנים", "טמאין", "מפני", "שיש", "להן", "מעשה"]) ∧
    (prepared79 m s = false ↔ m = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.ChildrensActsInPreparingShells
