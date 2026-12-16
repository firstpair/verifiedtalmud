import VerifiedTalmud.Catalog
/-! 11b:1. Read with Ameimar on 11a, where the feeding pit is accessible from every side. Compare the same side before and after designation. Measure the allowance in cubits perpendicular to the entrance. Four remain in front under either access arrangement. -/
namespace Talmud.SpaceBeforeTheDesignatedEntrance
open Catalog

def words : List String := ["אבל", "מייחד", "ליה", "פיתחא", "אין", "לו", "אלא", "ארבע", "אמות", "לפני", "פתחו"]

abbrev space476 (designated front : Bool) := if !designated || front then 4 else 0

theorem textualCase (f : Bool) :
    ((words.drop 0).take 4 = ["אבל", "מייחד", "ליה", "פיתחא"]) ∧
    (space476 false f ≠ space476 true f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    ((words.drop 4).take 7 = ["אין", "לו", "אלא", "ארבע", "אמות", "לפני", "פתחו"]) ∧
    (space476 d true = 4) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SpaceBeforeTheDesignatedEntrance
