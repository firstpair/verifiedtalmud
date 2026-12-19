import VerifiedTalmud.Catalog
/-! 24b:14. Freed. Needed. -/
namespace Talmud.NotFullyBlinded
open Catalog

def words : List String := ["ואי", "אשמועינן", "הא", "משום", "דסמיא", "לגמרי", "אבל", "התם", "דלא", "סמיא", "לגמרי", "אימא", "לא", "צריכא"]

abbrev needed4897 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["משום", "דסמיא", "לגמרי"]) ∧
    (needed4897 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["אבל", "התם", "דלא", "סמיא", "לגמרי", "אימא", "לא", "צריכא"]) ∧
    (needed4897 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotFullyBlinded
