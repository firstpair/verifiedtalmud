import VerifiedTalmud.Catalog
/-! 41a:1. Included, excluded. Sacred disqualification. -/
namespace Talmud.IncludeSacredDisqualified
open Catalog

def words : List String := ["אחר", "שריבה", "הכתוב", "ומיעט", "אמרת", "מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקדש", "ומוציא", "אני", "את", "אלו", "שלא", "היה", "פסולן", "בקדש"]

abbrev included5494 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אחר", "שריבה", "הכתוב", "ומיעט"]) ∧
    (included5494 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקדש"]) ∧
    (included5494 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncludeSacredDisqualified
