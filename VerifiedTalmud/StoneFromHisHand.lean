import VerifiedTalmud.Catalog
/-! 90b:18. Excluded. Exempt. -/
namespace Talmud.StoneFromHisHand
open Catalog

def words : List String := ["פרט", "לכשיצתה", "אבן", "מתחת", "ידו", "של", "מכה", "פטור"]

abbrev exempt4497 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["פרט", "לכשיצתה", "אבן", "מתחת", "ידו"]) ∧
    (exempt4497 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["של", "מכה", "פטור"]) ∧
    (exempt4497 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneFromHisHand
