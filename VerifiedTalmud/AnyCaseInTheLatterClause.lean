import VerifiedTalmud.Catalog
/-! 67a:2. The flag says whether the principle includes it. “Any case” in the latter clause. -/
namespace Talmud.AnyCaseInTheLatterClause
open Catalog

def words : List String := ["וניתנייה", "תנא", "כל", "מקום", "דסיפא", "לאתויי"]

abbrev included3007 (principle : Bool) : Bool := principle

theorem textualCase  :
    ((words.drop 0).take 1 = ["וניתנייה"]) ∧
    (included3007 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["תנא", "כל", "מקום", "דסיפא", "לאתויי"]) ∧
    (included3007 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnyCaseInTheLatterClause
