import VerifiedTalmud.Catalog
/-! 4b:9. The flag says whether she checked clean. From check to check. -/
namespace Talmud.FromCheckToCheck
open Catalog

def words : List String := ["פשיטא", "כיון", "דבדקה", "עצמה", "בשעה", "ראשונה", "ומצאת", "טהורה", "לא", "מטמינן", "לה", "מעת", "לעת", "איידי", "דתנא", "מעל\"ע", "ממעטת", "על", "יד", "מפקידה", "לפקידה", "תנא", "נמי", "מפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת"]

abbrev retro4123 (checkedClean : Bool) : Bool := !checkedClean

theorem textualCase  :
    ((words.drop 1).take 12 = ["כיון", "דבדקה", "עצמה", "בשעה", "ראשונה", "ומצאת", "טהורה", "לא", "מטמינן", "לה", "מעת", "לעת"]) ∧
    (retro4123 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["מפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת"]) ∧
    (retro4123 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromCheckToCheck
