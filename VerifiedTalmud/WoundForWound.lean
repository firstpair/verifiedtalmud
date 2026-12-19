import VerifiedTalmud.Catalog
/-! 85b:1. Unwitting. Two. -/
namespace Talmud.WoundForWound
open Catalog

def words : List String := ["לרבות", "שוגג", "כמזיד", "ואונס", "כרצון", "אם", "כן", "נכתוב", "קרא", "פצע", "בפצע", "מאי", "פצע", "תחת", "פצע", "ש\"מ", "תרתי"]

abbrev two5482 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["לרבות", "שוגג", "כמזיד", "ואונס", "כרצון"]) ∧
    (two5482 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 2 = ["ש\"מ", "תרתי"]) ∧
    (two5482 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoundForWound
