import VerifiedTalmud.Catalog
/-! 114b:6–7. Karet. Bamot permitted. -/
namespace Talmud.AfterMiddayBamot
open Catalog

def paragraph6 : List String := ["אימת", "אי", "נימא", "אחר", "חצות", "כרת", "נמי", "מחייב", "אלא", "לאו", "קודם", "חצות"]
def paragraph7 : List String := ["לעולם", "לאחר", "חצות", "ובשעת", "היתר", "הבמות", "קאי"]

def words : List String := paragraph6 ++ paragraph7
abbrev permitted4416 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["אי", "נימא", "אחר", "חצות", "כרת", "נמי", "מחייב"]) ∧
    (permitted4416 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["לעולם", "לאחר", "חצות", "ובשעת", "היתר", "הבמות", "קאי"]) ∧
    (permitted4416 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterMiddayBamot
