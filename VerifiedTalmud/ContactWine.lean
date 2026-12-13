import VerifiedTalmud.Catalog

namespace Talmud.ContactWine
open Catalog
set_option autoImplicit false

def follows (p : Person) (z w : Prop) := p=«rav-ashi» ∧ (z → w) ∧ (¬z → ¬w)

theorem compare (z w x y : Prop) (a : follows «rav-ashi» z w) (b : follows «rav-ashi» x y) : (z ↔ x) ↔ (w ↔ y) := by
  unfold follows at *
  grind

theorem recover (z w : Prop) (x : follows «rav-ashi» z w) : (follows «rav-ashi» (¬z) (¬w)) ∧ ¬follows «rav-ashi» (¬z) w := by
  unfold follows at *
  by_cases z <;> grind

end Talmud.ContactWine
