import VerifiedTalmud.Catalog
/-! 29a:1. Advice. Good advice. -/
namespace Talmud.BuildHousesGoodAdvice
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "(ירמיהו", "כט,", "ה)", "בנו", "בתים", "ושבו", "ונטעו", "גנות", "ואכלו", "את", "פרין", "מאי", "קאמר", "אלא", "עצה", "טובה", "קמ\"ל", "הכא", "נמי", "עצה", "טובה", "קמ\"ל", "תדע", "דכתיב", "(ירמיהו", "לב,", "יד)", "ונתתם", "בכלי", "חרש", "למען", "יעמדו", "ימים", "רבים"]

abbrev advice3966 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["בנו", "בתים", "ושבו"]) ∧
    (advice3966 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אלא", "עצה", "טובה", "קמ\"ל"]) ∧
    (advice3966 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuildHousesGoodAdvice
