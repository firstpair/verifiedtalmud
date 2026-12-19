import VerifiedTalmud.Catalog
/-! 85a:1. No. Slaughter and offer outside. -/
namespace Talmud.NoLessThanOutside
open Catalog

def words : List String := ["לא", "תהא", "פחותה", "משוחט", "בחוץ", "ומעלה", "בחוץ"]

abbrev liable4079 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לא", "תהא", "פחותה"]) ∧
    (liable4079 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["משוחט", "בחוץ", "ומעלה", "בחוץ"]) ∧
    (liable4079 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoLessThanOutside
