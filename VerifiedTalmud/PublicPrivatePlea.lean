import VerifiedTalmud.Catalog

namespace Talmud.PublicPrivatePlea
open Catalog
set_option autoImplicit false

def grounds (s w a n : Prop) := ((s ∨ w) ∧ (a ∨ n))

theorem independent (s a : Prop) : (grounds s False a False ↔ s ∧ a) ∧ (grounds s True a True) := by
  unfold grounds at *
  grind

theorem weaker (s w : Prop) : (grounds s w True False ∧ ¬grounds s w False False) ↔ s ∨ w := by
  unfold grounds at *
  grind

end Talmud.PublicPrivatePlea
