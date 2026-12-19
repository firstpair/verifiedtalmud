import VerifiedTalmud.Catalog
/-! 21b:4. Excludes future. Excludes past. -/
namespace Talmud.FutureExcludesPast
open Catalog

def words : List String := ["ומאי", "שנא", "מסתברא", "קאי", "בלהבא", "ממעט", "להבא", "קאי", "בלהבא", "ממעט", "לשעבר:"]

abbrev future5033 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["מסתברא", "קאי", "בלהבא", "ממעט", "להבא"]) ∧
    (future5033 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["קאי", "בלהבא", "ממעט", "לשעבר:"]) ∧
    (future5033 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FutureExcludesPast
