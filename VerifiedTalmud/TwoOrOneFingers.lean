import VerifiedTalmud.Catalog
/-! 23a:5. One or two. One obvious. -/
namespace Talmud.TwoOrOneFingers
open Catalog

def words : List String := ["ומה", "הן", "מוציאין", "אחת", "או", "שתים", "וכו'", "השתא", "שתים", "מוציאין", "אחת", "מבעיא"]

abbrev obvious5384 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומה", "הן", "מוציאין", "אחת", "או", "שתים"]) ∧
    (obvious5384 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["השתא", "שתים", "מוציאין", "אחת", "מבעיא"]) ∧
    (obvious5384 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOrOneFingers
