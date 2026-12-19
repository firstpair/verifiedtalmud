import VerifiedTalmud.Catalog
/-! 59b:1. The burnt offering. Already offered. -/
namespace Talmud.AlreadyOffered
open Catalog

def words : List String := ["(ויקרא", "יד,", "כ)", "והעלה", "הכהן", "את", "העולה", "שהעלה", "כבר"]

abbrev already3830 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["והעלה", "הכהן", "את", "העולה"]) ∧
    (already3830 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["שהעלה", "כבר"]) ∧
    (already3830 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlreadyOffered
