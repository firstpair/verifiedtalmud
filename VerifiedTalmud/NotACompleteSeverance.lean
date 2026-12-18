import VerifiedTalmud.Catalog
/-! 150b:1. The flag says whether the document completely severs. Yes. -/
namespace Talmud.NotACompleteSeverance
open Catalog

def words : List String := ["אמר", "ליה", "אנן", "משום", "דלאו", "כרות", "גיטא", "מתנינן", "לה"]

abbrev freed3315 (complete : Bool) : Bool := complete

theorem textualCase  :
    ((words.drop 0).take 7 = ["אמר", "ליה", "אנן", "משום", "דלאו", "כרות", "גיטא"]) ∧
    (freed3315 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["מתנינן", "לה"]) ∧
    (freed3315 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotACompleteSeverance
