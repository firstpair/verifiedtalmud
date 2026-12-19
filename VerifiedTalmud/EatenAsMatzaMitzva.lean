import VerifiedTalmud.Catalog
/-! 39b:24. Mitzva. A mitzva. -/
namespace Talmud.EatenAsMatzaMitzva
open Catalog

def words : List String := ["אימא", "רישא", "(ויקרא", "ו,", "ט)", "מצות", "תאכל", "במקום", "קדוש", "מצוה"]

abbrev mitzva3725 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אימא", "רישא"]) ∧
    (mitzva3725 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["מצות", "תאכל", "במקום", "קדוש", "מצוה"]) ∧
    (mitzva3725 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EatenAsMatzaMitzva
