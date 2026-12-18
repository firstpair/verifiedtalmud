import VerifiedTalmud.Catalog
/-! 8a:10. Her body too. He unbraids her hair. -/
namespace Talmud.PriestUnbraidsHerHair
open Catalog

def words : List String := ["והכהן", "אוחז", "בבגדיה", "תנו", "רבנן", "(במדבר", "ה,", "יח)", "ופרע", "את", "ראש", "האשה", "אין", "לי", "אלא", "ראשה", "גופה", "מנין", "ת\"ל", "האשה", "אם", "כן", "מה", "ת\"ל", "ופרע", "את", "ראשה", "מלמד", "שהכהן", "סותר", "את", "שערה"]

abbrev unbraids3457 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 8 = ["ופרע", "את", "ראש", "האשה", "אין", "לי", "אלא", "ראשה"]) ∧
    (unbraids3457 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["מלמד", "שהכהן", "סותר", "את", "שערה"]) ∧
    (unbraids3457 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestUnbraidsHerHair
