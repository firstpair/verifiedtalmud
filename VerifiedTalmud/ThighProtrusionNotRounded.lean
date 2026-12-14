import VerifiedTalmud.Catalog
/-! 92b:2. The prohibition needs the spoon of the thigh; the first flag marks a protrusion of flesh, the second that it is rounded. It has a protrusion that is not rounded; only a rounded protrusion counts as the spoon of the thigh. -/
namespace Talmud.ThighProtrusionNotRounded
open Catalog

def words : List String := ["ואינו", "נוהג", "בעוף:", "והא", "קא", "חזינן", "דאית", "ליה", "אית", "ליה", "ולא", "עגיל"]

abbrev hasThighSpoon (protrusion rounded : Bool) : Bool := protrusion && rounded

theorem textualCase  :
    ((words.drop 3).take 5 = ["והא", "קא", "חזינן", "דאית", "ליה"]) ∧
    (hasThighSpoon true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p r : Bool) :
    ((words.drop 8).take 4 = ["אית", "ליה", "ולא", "עגיל"]) ∧
    (hasThighSpoon p r = true ↔ (p = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.ThighProtrusionNotRounded
