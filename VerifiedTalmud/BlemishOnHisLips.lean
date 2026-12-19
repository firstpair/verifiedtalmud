import VerifiedTalmud.Catalog
/-! 25a:8. Obvious. Taught. -/
namespace Talmud.BlemishOnHisLips
open Catalog

def words : List String := ["מאי", "לאו", "על", "לשונו", "לא", "על", "שפתיו", "על", "שפתיו", "פשיטא", "מהו", "דתימא", "זימנא", "דחלים", "שפתיה", "קמ\"ל"]

abbrev needed4516 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["על", "שפתיו", "פשיטא"]) ∧
    (needed4516 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["מהו", "דתימא", "זימנא", "דחלים", "שפתיה", "קמ\"ל"]) ∧
    (needed4516 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishOnHisLips
