import VerifiedTalmud.Catalog
/-! 51b:8. For an already accepted deposit, zero denotes the depositor, one the husband and two the master. Compare roles across the two cases assuming equal survival status. Both cases share the initial restriction. For either depositor, a return to the depositor is required precisely while alive. The child case continues separately. -/
namespace Talmud.ReturnOfAnAcceptedDeposit
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "מקבלין", "פקדונות", "לא", "מן", "הנשים", "ולא", "מן", "העבדים", "ולא", "מן", "התינוקות", "קבל", "מן", "האשה", "יחזיר", "לאשה", "ואם", "מתה", "יחזיר", "לבעלה", "קבל", "מן", "העבד", "יחזיר", "לעבד", "ואם", "מת", "יחזיר", "לרבו"]

abbrev recipient2119 (wife alive : Bool) : Nat := if alive then 0 else if wife then 1 else 2

theorem textualCase (a : Bool) :
    ((words.drop 14).take 9 = ["קבל", "מן", "האשה", "יחזיר", "לאשה", "ואם", "מתה", "יחזיר", "לבעלה"] ∧
     (words.drop 23).take 9 = ["קבל", "מן", "העבד", "יחזיר", "לעבד", "ואם", "מת", "יחזיר", "לרבו"]) ∧
    (recipient2119 true a ≠ recipient2119 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w a : Bool) :
    ((words.drop 2).take 3 = ["אין", "מקבלין", "פקדונות"] ∧
     (words.drop 14).take 5 = ["קבל", "מן", "האשה", "יחזיר", "לאשה"] ∧
     (words.drop 23).take 5 = ["קבל", "מן", "העבד", "יחזיר", "לעבד"]) ∧
    (recipient2119 w a = 0 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.ReturnOfAnAcceptedDeposit
