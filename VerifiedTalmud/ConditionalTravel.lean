import VerifiedTalmud.Catalog

namespace Talmud.ConditionalTravel
open Catalog
set_option autoImplicit false

def result (p : Person) (g b q : Prop) := p=«rava» ∧ b ∧ (q ↔ g)

theorem independent (g b q : Prop) (x : result «rava» g b q) : (b ∧ ¬q ↔ ¬g) := by
  unfold result at *
  grind

theorem reverse (g b q : Prop) (x : result «rava» g b q) : result «rava» (¬g) b (¬q) ∧ ¬result «rava» (¬g) b q := by
  unfold result at *
  grind

end Talmud.ConditionalTravel
