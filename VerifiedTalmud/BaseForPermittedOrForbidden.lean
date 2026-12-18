import VerifiedTalmud.Catalog
/-! 117a:1. The flag says whether it is a base for a permitted object. A base for a forbidden object. -/
namespace Talmud.BaseForPermittedOrForbidden
open Catalog

def words : List String := ["מי", "דמי", "התם", "נעשה", "בסיס", "לדבר", "המותר", "הכא", "נעשה", "בסיס", "לדבר", "האסור", "אלא", "הכי", "קאמרי", "ליה", "אם", "מצילין", "תיק", "של", "ספר", "עם", "הספר", "ואע\"פ", "שיש", "בתוכו", "מעות", "לא", "נטלטל", "עור", "אגב", "בשר", "מי", "דמי", "התם", "נעשה", "בסיס", "לדבר", "האסור", "ולדבר", "המותר", "הכא", "כולו", "נעשה", "בסיס", "לדבר", "האסור", "אלא", "הכי", "קאמרי", "ליה", "אם", "מביאין", "תיק", "שיש", "בתוכו", "מעות", "מעלמא", "להציל", "בו", "ספר", "תורה", "לא", "נטלטל", "עור", "אגב", "בשר"]

abbrev mayMove3453 (permittedBase : Bool) : Bool := permittedBase

theorem textualCase  :
    ((words.drop 2).take 5 = ["התם", "נעשה", "בסיס", "לדבר", "המותר"]) ∧
    (mayMove3453 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["הכא", "נעשה", "בסיס", "לדבר", "האסור"]) ∧
    (mayMove3453 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaseForPermittedOrForbidden
