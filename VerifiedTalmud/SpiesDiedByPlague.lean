import VerifiedTalmud.Catalog
/-! 109b:10. No; two deaths are counted. In this world by plague, and for the world to come. -/
namespace Talmud.SpiesDiedByPlague
open Catalog

def words : List String := ["מרגלים", "אין", "להם", "חלק", "לעולם", "הבא", "שנאמר", "(במדבר", "יד,", "לז)", "וימותו", "האנשים", "מוציאי", "דבת", "הארץ", "רעה", "במגפה", "וימותו", "בעולם", "הזה", "במגפה", "לעולם", "הבא:"]

abbrev deaths2566 : List String := ["this world","world to come"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["מרגלים", "אין", "להם", "חלק", "לעולם", "הבא"]) ∧
    (deaths2566.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["וימותו", "בעולם", "הזה", "במגפה", "לעולם", "הבא:"]) ∧
    (deaths2566 = ["this world","world to come"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesDiedByPlague
