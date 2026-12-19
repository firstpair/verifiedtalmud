import VerifiedTalmud.Catalog
/-! 4a:3. Forbidden. Two lessons. -/
namespace Talmud.WineAndStrongDrink
open Catalog

def words : List String := ["ורבנן", "נמי", "הא", "מיבעי", "ליה", "לאסור", "יין", "מצוה", "כיין", "רשות", "א\"כ", "לימא", "קרא", "מיין", "מאי", "ושכר", "שמעת", "מינה", "תרתי"]

abbrev two4216 : Nat := 2

theorem textualCase  :
    ((words.drop 5).take 5 = ["לאסור", "יין", "מצוה", "כיין", "רשות"]) ∧
    (two4216 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["ושכר", "שמעת", "מינה", "תרתי"]) ∧
    (two4216 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineAndStrongDrink
