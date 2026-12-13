import VerifiedTalmud.Catalog

namespace Talmud.TestimonyCore
open Catalog
set_option autoImplicit false

def survives (p : Person) (i : Prop) := p=«rav» ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬i

theorem shared (i : Prop) : (survives «rav» i ∧ survives «rabbi-yochanan-b-napacha» i) ↔ ¬i := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold survives at *
  grind

theorem reverse (i : Prop) : (survives «rabbi-yochanan-b-napacha» i ↔ ¬survives «rabbi-yochanan-b-napacha» (¬i)) ∧ (survives «rav» i ∧ survives «rav» (¬i)) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold survives at *
  grind

end Talmud.TestimonyCore
