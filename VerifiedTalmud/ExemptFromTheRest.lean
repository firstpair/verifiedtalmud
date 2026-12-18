import VerifiedTalmud.Catalog
/-! 34a:6. The flag says whether it concerns the rest. The rest. -/
namespace Talmud.ExemptFromTheRest
open Catalog

def words : List String := ["ולמאן", "דאמר", "דרבנן", "מאי", "טעמייהו", "דרבנן", "דפטרי", "כי", "קא", "פטרי", "רבנן", "אשארא"]

abbrev exempt3349 (rest : Bool) : Bool := rest

theorem textualCase  :
    ((words.drop 0).take 7 = ["ולמאן", "דאמר", "דרבנן", "מאי", "טעמייהו", "דרבנן", "דפטרי"]) ∧
    (exempt3349 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["כי", "קא", "פטרי", "רבנן", "אשארא"]) ∧
    (exempt3349 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptFromTheRest
