import VerifiedTalmud.Catalog
/-! 36a:5. The flag says whether there is loss. All the more not. -/
namespace Talmud.NoLossOfProduce
open Catalog

def words : List String := ["או", "דלמא", "מה", "הכא", "דאיכא", "הפסד", "פירות", "אמרת", "לא", "התם", "דליכא", "הפסד", "פירות", "לא", "כל", "שכן"]

abbrev mayMove3222 (loss : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 9 = ["או", "דלמא", "מה", "הכא", "דאיכא", "הפסד", "פירות", "אמרת", "לא"]) ∧
    (mayMove3222 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["התם", "דליכא", "הפסד", "פירות", "לא", "כל", "שכן"]) ∧
    (mayMove3222 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoLossOfProduce
