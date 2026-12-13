import VerifiedTalmud.Catalog

namespace Talmud.PlanterDirection
open Catalog
set_option autoImplicit false

def repeatGift (s d : Prop) := (¬s ∧ d)

theorem reverse (s d : Prop) : (repeatGift s d ∨ repeatGift d s) ↔ (s ↔ ¬d) := by
  unfold repeatGift at *
  grind

theorem edibility (s d : Prop) (h : s ↔ ¬d) : ¬ repeatGift s d ↔ repeatGift d s := by
  unfold repeatGift at *
  grind

end Talmud.PlanterDirection
