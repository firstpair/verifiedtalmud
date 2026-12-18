import VerifiedTalmud.Catalog
/-! 9b:8. Count the warnings. One as well. -/
namespace Talmud.ManyOfferingsOrOne
open Catalog

def words : List String := ["מתני'", "המקנא", "לאשתו", "ע\"י", "אנשים", "הרבה", "ומצורע", "שנתנגע", "נגעים", "הרבה"]

abbrev offerings2319 (warnings : Nat) := min warnings 1

theorem textualCase  :
    ((words.drop 1).take 5 = ["המקנא", "לאשתו", "ע\"י", "אנשים", "הרבה"]) ∧
    (offerings2319 5 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ומצורע", "שנתנגע", "נגעים", "הרבה"]) ∧
    (offerings2319 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManyOfferingsOrOne
