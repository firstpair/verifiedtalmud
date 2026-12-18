import VerifiedTalmud.Catalog
/-! 16b:1. The flag says whether two brought it. No. -/
namespace Talmud.TwoAgentsNeedNotDeclare
open Catalog

def words : List String := ["כשר", "אלמא", "קסבר", "שנים", "שהביאו", "גט", "ממדינת", "הים", "אין", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם"]

abbrev mustDeclare3423 (two : Bool) : Bool := !two

theorem textualCase  :
    ((words.drop 0).take 1 = ["כשר"]) ∧
    (mustDeclare3423 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 12 = ["שנים", "שהביאו", "גט", "ממדינת", "הים", "אין", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם"]) ∧
    (mustDeclare3423 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAgentsNeedNotDeclare
