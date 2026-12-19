import VerifiedTalmud.Catalog
/-! 108a:2. No share. Died in both worlds. -/
namespace Talmud.SpiesHaveNoShare
open Catalog

def words : List String := ["(מרגלים", "אין", "להם", "חלק", "לעולם", "הבא", "שנאמר", "(במדבר", "יד,", "לז)", "וימותו", "האנשים", "מוציאי", "דבת", "הארץ", "רעה", "במגפה", "לפני", "ה'", "וימותו", "בעולם", "הזה", "במגפה", "לעולם", "הבא)"]

abbrev share3622 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 6 = ["אין", "להם", "חלק", "לעולם", "הבא", "שנאמר"]) ∧
    (share3622 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["וימותו", "בעולם", "הזה", "במגפה", "לעולם", "הבא)"]) ∧
    (share3622 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesHaveNoShare
