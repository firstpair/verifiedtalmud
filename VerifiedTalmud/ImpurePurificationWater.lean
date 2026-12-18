import VerifiedTalmud.Catalog
/-! 93a:3. The flag says whether it was rendered impure. A menstruant is sprinkled. -/
namespace Talmud.ImpurePurificationWater
open Catalog

def words : List String := ["דתניא", "ר'", "אלעזר", "אומר", "מי", "חטאת", "שנטמאו", "מטהרין", "שהרי", "נדה", "מזין", "עליה"]

abbrev purifies3382 (impure : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["מי", "חטאת", "שנטמאו", "מטהרין"]) ∧
    (purifies3382 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["שהרי", "נדה", "מזין", "עליה"]) ∧
    (purifies3382 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurePurificationWater
