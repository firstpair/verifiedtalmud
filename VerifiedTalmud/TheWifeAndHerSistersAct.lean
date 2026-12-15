import VerifiedTalmud.Catalog
/-! 95a:1. Hold the wife’s own qualifying conduct fixed. Track only the prohibition on the wife. Include the stated absence of a decree for error. Assume no other ground. -/
namespace Talmud.TheWifeAndHerSistersAct
open Catalog

def words : List String := ["אחות", "אשה", "דבמזיד", "לא", "אסירא", "מדאורייתא", "בשוגג", "לא", "גזרו", "בה", "רבנן", "ומנלן", "דלא", "אסירא", "דתניא", "(במדבר", "ה,", "יג)", "אותה", "אותה", "שכיבתה", "אוסרתה", "ואין", "שכיבת", "אחותה", "אוסרתה"]

abbrev forbidden (own sister : Bool) := own || (sister && false)

theorem textualCase (w : Bool) :
    ((words.drop 19).take 7 = ["אותה", "שכיבתה", "אוסרתה", "ואין", "שכיבת", "אחותה", "אוסרתה"]) ∧
    (forbidden w true = forbidden w false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 0).take 11 = ["אחות", "אשה", "דבמזיד", "לא", "אסירא", "מדאורייתא", "בשוגג", "לא", "גזרו", "בה", "רבנן"]) ∧
    (forbidden w s = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheWifeAndHerSistersAct
