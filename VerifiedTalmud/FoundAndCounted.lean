import VerifiedTalmud.Catalog
/-! 16a:15. Not needed. Found and counted. -/
namespace Talmud.FoundAndCounted
open Catalog

def words : List String := ["קידשום", "השתא", "הא", "אמרינן", "לקמן", "דלא", "צריכא", "לקדושי", "אלא", "מצאו", "אלו", "ומנאום"]

abbrev sanctified3668 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["קידשום"]) ∧
    (sanctified3668 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["אלא", "מצאו", "אלו", "ומנאום"]) ∧
    (sanctified3668 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundAndCounted
