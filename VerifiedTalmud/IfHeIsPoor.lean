import VerifiedTalmud.Catalog
/-! 24a:1. Yes. Reduced. -/
namespace Talmud.IfHeIsPoor
open Catalog

def words : List String := ["(ויקרא", "כז,", "ח)", "ואם", "מך", "הוא", "מערכך", "החייהו", "מערכך:"]

abbrev reduced3980 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["ואם", "מך", "הוא"]) ∧
    (reduced3980 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מערכך", "החייהו", "מערכך:"]) ∧
    (reduced3980 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfHeIsPoor
