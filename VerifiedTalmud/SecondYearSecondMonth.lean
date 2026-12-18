import VerifiedTalmud.Catalog
/-! 3a:13. The second year, second month. “He began to build.” -/
namespace Talmud.SecondYearSecondMonth
open Catalog

def words : List String := ["ואומר", "ויהי", "בשנה", "השנית", "בחדש", "השני", "וגו'", "ואומר", "בחדש", "השלישי", "לצאת", "בני", "ישראל", "וגו'", "ואומר", "ויחל", "לבנות", "וגו'"]

abbrev verses2772 : List String := ["second year","third month","began to build"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואומר", "ויהי", "בשנה", "השנית", "בחדש", "השני"]) ∧
    (verses2772.head? = some "second year") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["ואומר", "ויחל", "לבנות"]) ∧
    (verses2772.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondYearSecondMonth
