import VerifiedTalmud.Catalog

namespace Talmud.TentPurpose
open Catalog
set_option autoImplicit false

def inherits (p : Person) (f t : Prop) := p=«rav-nahman-b-yitzhak» ∧ (f ∧ t)

theorem exception (f t : Prop) : (f ∧ ¬inherits «rav-nahman-b-yitzhak» f t) ↔ f ∧ ¬t := by
  unfold inherits at *
  grind

theorem contrast (f t u : Prop) (h : f) : (¬(inherits «rav-nahman-b-yitzhak» f t ↔ inherits «rav-nahman-b-yitzhak» f u)) ↔ (t ↔ ¬u) := by
  unfold inherits at *
  grind

end Talmud.TentPurpose
