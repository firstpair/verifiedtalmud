import VerifiedTalmud.Catalog
/-! 138a:1. Protested first. Silent first. -/
namespace Talmud.ProtestingFirst
open Catalog

def words : List String := ["כאן", "בצווח", "מעיקרא", "כאן", "בשותק", "מעיקרא", "ולבסוף", "צווח"]

abbrev differs4336 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאן", "בצווח", "מעיקרא"]) ∧
    (differs4336 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["כאן", "בשותק", "מעיקרא", "ולבסוף", "צווח"]) ∧
    (differs4336 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProtestingFirst
