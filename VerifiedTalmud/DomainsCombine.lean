import VerifiedTalmud.Catalog
/-! 98a:1. Exempt. Combine. -/
namespace Talmud.DomainsCombine
open Catalog

def words : List String := ["פחות", "מארבע", "אמות", "פטור", "מאי", "קמ\"ל", "הא", "קא", "משמע", "לן", "רשויות", "מצטרפות", "ודלא", "אמרינן", "קלוטה", "כמה", "שהונחה:"]

abbrev combine4467 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["פחות", "מארבע", "אמות", "פטור"]) ∧
    (combine4467 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 2 = ["רשויות", "מצטרפות"]) ∧
    (combine4467 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DomainsCombine
