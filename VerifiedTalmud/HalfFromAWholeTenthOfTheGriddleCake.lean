import VerifiedTalmud.Catalog
/-! 50b:6–7. Amounts are in tenths of a tenth of an ephah. Without “half of it”, one might bring a half-tenth from home in the morning and another in the evening: each offered half is five. He brings a whole tenth (ten units) and divides it: half of a whole, not a half brought alone. -/
namespace Talmud.HalfFromAWholeTenthOfTheGriddleCake
open Catalog

def paragraph6 : List String := ["גמ׳", "ת\"ר", "אילו", "נאמר", "מנחה", "מחצית", "הייתי", "אומר", "מביא", "חצי", "עשרון", "מביתו", "שחרית", "ומקריב", "חצי", "עשרון", "מביתו", "ערבית", "ומקריב"]
def paragraph7 : List String := ["ת\"ל", "(ויקרא", "ו,", "יג)", "מחציתה", "בבקר", "ומחציתה", "בערב", "מחצה", "משלם", "הוא", "מקריב", "הא", "כיצד", "מביא", "עשרון", "שלם", "וחוצהו", "ומקריב", "מחצה", "בבקר", "ומחצה", "בין", "הערבים"]

def words : List String := paragraph6 ++ paragraph7
abbrev offeredHalf (tenths : Nat) : Nat := tenths * 5
abbrev fromWhole (brought : Nat) : Bool := brought == 10

theorem textualCase  :
    ((words.drop 4).take 9 = ["מנחה", "מחצית", "הייתי", "אומר", "מביא", "חצי", "עשרון", "מביתו", "שחרית"]) ∧
    (offeredHalf 1 = 5 ∧ offeredHalf 1 + offeredHalf 1 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 10 = ["מחצה", "משלם", "הוא", "מקריב", "הא", "כיצד", "מביא", "עשרון", "שלם", "וחוצהו"]) ∧
    (fromWhole 10 = true ∧ fromWhole 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfFromAWholeTenthOfTheGriddleCake
