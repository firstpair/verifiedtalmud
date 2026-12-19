import VerifiedTalmud.Catalog
/-! 87a:1. Form. We divorced. -/
namespace Talmud.CollectiveDivorceForm
open Catalog

def words : List String := ["אפילו", "זמן", "אחד", "לכולן", "נמי", "הוי", "טופס", "אלא", "היכי", "דמי", "כלל", "דכתב", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית"]

abbrev form5210 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["אפילו", "זמן", "אחד", "לכולן", "נמי", "הוי", "טופס"]) ∧
    (form5210 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו"]) ∧
    (form5210 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectiveDivorceForm
