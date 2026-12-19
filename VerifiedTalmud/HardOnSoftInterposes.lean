import VerifiedTalmud.Catalog
/-! 57a:14. Excluded. Interposes. -/
namespace Talmud.HardOnSoftInterposes
open Catalog

def words : List String := ["ואלא", "למעוטי", "דחוטי", "פשתן", "השתא", "קשה", "על", "גבי", "קשה", "חוצץ", "קשה", "על", "גבי", "רך", "מיבעיא"]

abbrev interposes5178 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואלא", "למעוטי", "דחוטי", "פשתן"]) ∧
    (interposes5178 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["השתא", "קשה", "על", "גבי", "קשה", "חוצץ"]) ∧
    (interposes5178 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HardOnSoftInterposes
