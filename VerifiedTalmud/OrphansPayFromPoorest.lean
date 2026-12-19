import VerifiedTalmud.Catalog
/-! 50b:1. Adults too. Oath and poorest land. -/
namespace Talmud.OrphansPayFromPoorest
open Catalog

def words : List String := ["יתומין", "שאמרו", "גדולים", "וא\"צ", "לומר", "קטנים", "בין", "לשבועה", "בין", "לזיבורית:"]

abbrev poorest4112 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["יתומין", "שאמרו", "גדולים"]) ∧
    (poorest4112 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["בין", "לשבועה", "בין", "לזיבורית:"]) ∧
    (poorest4112 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrphansPayFromPoorest
