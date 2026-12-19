import VerifiedTalmud.Catalog
/-! 112a:1. Life. Wage. -/
namespace Talmud.RiskedLifeForWage
open Catalog

def words : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לכדתניא", "(דברים", "כד,", "טו)", "ואליו", "הוא", "נושא", "את", "נפשו", "מפני", "מה", "עלה", "זה", "בכבש", "ונתלה", "באילן", "ומסר", "את", "עצמו", "למיתה", "לא", "על", "שכרו"]

abbrev wage5509 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 5 = ["ואליו", "הוא", "נושא", "את", "נפשו"]) ∧
    (wage5509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["ומסר", "את", "עצמו", "למיתה", "לא", "על", "שכרו"]) ∧
    (wage5509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RiskedLifeForWage
