import VerifiedTalmud.Catalog
/-! 15a:1. Yes. Generations. -/
namespace Talmud.SoForGenerations
open Catalog

def words : List String := ["וכן", "תעשו", "לדורות"]

abbrev generations5321 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וכן"]) ∧
    (generations5321 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["תעשו", "לדורות"]) ∧
    (generations5321 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoForGenerations
