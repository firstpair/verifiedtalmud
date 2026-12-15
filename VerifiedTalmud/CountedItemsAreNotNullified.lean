import VerifiedTalmud.Catalog
/-! 73a:1. The first flag marks an item sold by count, the second a Torah prohibition. A counted item is not nullified even under a rabbinic prohibition. All the more so it is not nullified; only an uncounted item under a rabbinic prohibition is. -/
namespace Talmud.CountedItemsAreNotNullified
open Catalog

def words : List String := ["כל", "דבר", "שיש", "בו", "מנין", "אפילו", "בדרבנן", "לא", "בטיל", "וכל", "שכן", "בדאורייתא"]

abbrev nullified (counted torahLaw : Bool) : Bool := !counted && !torahLaw

theorem textualCase (t : Bool) :
    ((words.drop 0).take 9 = ["כל", "דבר", "שיש", "בו", "מנין", "אפילו", "בדרבנן", "לא", "בטיל"]) ∧
    (nullified true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 9).take 3 = ["וכל", "שכן", "בדאורייתא"]) ∧
    (nullified true true = false ∧ nullified false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountedItemsAreNotNullified
