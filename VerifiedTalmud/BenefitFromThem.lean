import VerifiedTalmud.Catalog
/-! 149a:1. Asked. Unresolved. -/
namespace Talmud.BenefitFromThem
open Catalog

def words : List String := ["יהנה", "בהן", "מהי", "דניהוי", "כולהו", "מתנה", "קאמר", "או", "דלמא", "ליתהני", "מינייהו", "מידי", "קאמר", "יראה", "בהן", "מהו", "יעמוד", "בהן", "מהו", "ישען", "בהן", "מהו", "תיקו"]

abbrev resolved5653 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["יהנה", "בהן", "מהי"]) ∧
    (resolved5653 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["ישען", "בהן", "מהו", "תיקו"]) ∧
    (resolved5653 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitFromThem
