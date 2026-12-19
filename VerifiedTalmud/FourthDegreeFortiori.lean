import VerifiedTalmud.Catalog
/-! 19a:1. Impure. Fortiori. -/
namespace Talmud.FourthDegreeFortiori
open Catalog

def words : List String := ["בכל", "טמא", "לא", "יאכל", "מי", "לא", "עסקינן", "דנגע", "בשני", "רביעי", "מקל", "וחומר", "כדאמרינן"]

abbrev fourth5687 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["בכל", "טמא", "לא", "יאכל"]) ∧
    (fourth5687 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["דנגע", "בשני", "רביעי", "מקל", "וחומר"]) ∧
    (fourth5687 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourthDegreeFortiori
