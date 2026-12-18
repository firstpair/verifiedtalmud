import VerifiedTalmud.Catalog
/-! 76b:2. From the nazirite. Wine. -/
namespace Talmud.SheikharFromTheNazirite
open Catalog

def words : List String := ["אלא", "יליף", "שכר", "שכר", "מנזיר", "מה", "להלן", "יין", "אף", "כאן", "יין"]

abbrev meaning3306 : String := "wine"

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "יליף", "שכר", "שכר", "מנזיר"]) ∧
    (meaning3306 = "wine") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["מה", "להלן", "יין", "אף", "כאן", "יין"]) ∧
    (meaning3306 = "wine") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheikharFromTheNazirite
