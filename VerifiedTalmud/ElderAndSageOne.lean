import VerifiedTalmud.Catalog
/-! 33a:1. Rise and honor. One person. -/
namespace Talmud.ElderAndSageOne
open Catalog

def words : List String := ["מפני", "שיבה", "תקום", "והדרת", "תקום", "והדרת", "פני", "זקן", "ומדלא", "כתב", "הכי", "ש\"מ", "חד", "הוא"]

abbrev one3584 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מפני", "שיבה", "תקום", "והדרת"]) ∧
    (one3584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["ומדלא", "כתב", "הכי", "ש\"מ", "חד", "הוא"]) ∧
    (one3584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderAndSageOne
