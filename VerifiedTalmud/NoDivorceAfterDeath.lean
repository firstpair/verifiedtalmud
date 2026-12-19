import VerifiedTalmud.Catalog
/-! 2b:7. Not a divorce. No divorce. -/
namespace Talmud.NoDivorceAfterDeath
open Catalog

def words : List String := ["ודלמא", "לעולם", "אימא", "לך", "חלה", "נמי", "אינו", "גט", "והיא", "גופא", "קמ\"ל", "דאין", "גט", "לאחר", "מיתה"]

abbrev divorce4390 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 4 = ["חלה", "נמי", "אינו", "גט"]) ∧
    (divorce4390 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["דאין", "גט", "לאחר", "מיתה"]) ∧
    (divorce4390 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDivorceAfterDeath
