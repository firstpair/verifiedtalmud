import VerifiedTalmud.Catalog
/-! 48a:6. The claimants are the creditor’s heirs throughout. False denotes the original debtor and true the debtor’s heirs. Test only the oath condition and assume the other requirements for recovery are met. -/
namespace Talmud.OrphansCollectingFromOrphans
open Catalog

def words : List String := ["כשם", "שאמרו", "הפוגמת", "כתובתה", "[וכו']", "וכן", "היתומים", "לא", "יפרעו:", "ממאן", "אילימא", "מלוה", "אבוהון", "שקיל", "בלא", "שבועה", "ואינהו", "בשבועה", "הכי", "קאמר", "וכן", "היתומים", "מן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]

abbrev oath (broad heirsOfDebtor : Bool) := broad || heirsOfDebtor
abbrev passes (broad heirsOfDebtor sworn : Bool) := !oath broad heirsOfDebtor || sworn

theorem textualCase (h : Bool) :
    ((words.drop 9).take 9 = ["ממאן", "אילימא", "מלוה", "אבוהון", "שקיל", "בלא", "שבועה", "ואינהו", "בשבועה"] ∧
     (words.drop 20).take 8 = ["וכן", "היתומים", "מן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]) ∧
    (oath true h ≠ oath false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h s : Bool) :
    ((words.drop 20).take 8 = ["וכן", "היתומים", "מן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]) ∧
    (passes false h s = false ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.OrphansCollectingFromOrphans
