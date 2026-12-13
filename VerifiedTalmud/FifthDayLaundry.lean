import VerifiedTalmud.Catalog

namespace Talmud.FifthDayLaundry
open Catalog
set_option autoImplicit false

def week (w t a b : Prop) := ((a ↔ w ∧ ¬t) ∧ (b ↔ w ∧ ¬t))

theorem agreement (w t a b : Prop) (h : week w t a b) : (a ↔ b) ∧ (w ∧ ¬a ↔ w ∧ t) := by
  unfold week at *
  grind

theorem exception (w a b : Prop) (h : week w False a b) : (week w True a b ↔ ¬w) := by
  unfold week at *
  grind

end Talmud.FifthDayLaundry
