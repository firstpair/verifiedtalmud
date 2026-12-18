import VerifiedTalmud.Catalog
import VerifiedTalmud.TeachingStudentsInTheMarket
/-! 16b:1. Rabbi Yehuda HaNasi’s explanation runs from 16a:23 to 16b:1. The comparison concludes both halves with the same word for concealment. Use the preceding model of Rabbi Yehuda HaNasi’s decree concerning instruction of students. This tests its stated scope alone. -/
namespace Talmud.TheConcealedComparisonInTheStudyHall
open Catalog

def words : List String := ["אף", "דברי", "תורה", "בסתר"]

abbrev previous1688 := Talmud.TeachingStudentsInTheMarket.words
abbrev market1688 := Talmud.TeachingStudentsInTheMarket.market172
def inPassage (p : Person) : Bool := [«rabi»].contains p

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["אף", "דברי", "תורה", "בסתר"]) ∧
    (previous1688.drop 19 ++ words = ["מה","ירך","בסתר","אף","דברי","תורה","בסתר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["אף", "דברי", "תורה", "בסתר"]) ∧
    (market1688 s true ≠ market1688 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheConcealedComparisonInTheStudyHall
