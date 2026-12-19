import VerifiedTalmud.Catalog
/-! 15b:1. The flag says whether days only. Depends on act. -/
namespace Talmud.DaysAndJumpsPattern
open Catalog

def words : List String := ["לא", "שנו", "אלא", "שאין", "לה", "וסת", "לימים", "אלא", "יש", "לה", "וסת", "לימים", "ולקפיצות", "כיון", "דבמעשה", "תליא", "מילתא", "אימא", "לא", "קפיץ", "ולא", "חזאי", "אבל", "יש", "לה", "וסת", "לימים", "אסורה", "לשמש"]

abbrev forbidden5288 (daysOnly : Bool) : Bool := daysOnly

theorem textualCase  :
    ((words.drop 22).take 7 = ["אבל", "יש", "לה", "וסת", "לימים", "אסורה", "לשמש"]) ∧
    (forbidden5288 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 9 = ["כיון", "דבמעשה", "תליא", "מילתא", "אימא", "לא", "קפיץ", "ולא", "חזאי"]) ∧
    (forbidden5288 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaysAndJumpsPattern
