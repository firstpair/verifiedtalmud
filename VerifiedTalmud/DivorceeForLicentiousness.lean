import VerifiedTalmud.Catalog
/-! 83b:1. The flag says whether it concerns licentiousness. Outside. -/
namespace Talmud.DivorceeForLicentiousness
open Catalog

def words : List String := ["הרי", "גרושה", "אצלו", "בזנות", "אלא", "בחוץ"]

abbrev divorcee3341 (licentious : Bool) : Bool := licentious

theorem textualCase  :
    ((words.drop 0).take 4 = ["הרי", "גרושה", "אצלו", "בזנות"]) ∧
    (divorcee3341 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["אלא", "בחוץ"]) ∧
    (divorcee3341 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceeForLicentiousness
