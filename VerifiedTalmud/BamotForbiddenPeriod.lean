import VerifiedTalmud.Catalog
/-! 51b:1. Consecrated items. During prohibition. -/
namespace Talmud.BamotForbiddenPeriod
open Catalog

def words : List String := ["עד", "כאן", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "איסור", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]

abbrev forbidden4594 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["עד", "כאן", "הוא", "מדבר", "בקדשים"]) ∧
    (forbidden4594 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["והקריבן", "בשעת", "איסור", "הבמות"]) ∧
    (forbidden4594 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BamotForbiddenPeriod
