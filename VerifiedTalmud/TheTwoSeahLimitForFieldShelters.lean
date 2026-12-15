import VerifiedTalmud.Catalog
/-! 22a:18. Measure area in a common subdivision with unit denoting the area of one beit seah. Keep the use of the dwelling fixed and vary its area. -/
namespace Talmud.TheTwoSeahLimitForFieldShelters
open Catalog

def words : List String := ["וכל", "דירה", "שתשמישה", "לאויר", "כגון", "בורגנין", "שבשדות", "בית", "סאתים", "מותר", "יתר", "מבית", "סאתים", "אסור:"]

abbrev permitted56 (area unit : Nat) := area ≤ 2*unit

theorem textualCase (u : Nat) :
    ((words.drop 0).take 10 = ["וכל", "דירה", "שתשמישה", "לאויר", "כגון", "בורגנין", "שבשדות", "בית", "סאתים", "מותר"]) ∧
    (permitted56 (u+u) u) := by
  refine ⟨by decide, ?_⟩
  unfold permitted56
  omega

theorem consequence (a u d : Nat) :
    ((words.drop 10).take 4 = ["יתר", "מבית", "סאתים", "אסור:"]) ∧
    (permitted56 a u → (¬ permitted56 (a+d) u ↔ 2*u-a < d)) := by
  refine ⟨by decide, ?_⟩
  unfold permitted56
  omega

end Talmud.TheTwoSeahLimitForFieldShelters
