import VerifiedTalmud.Catalog

namespace Talmud.DesertSanctityReversal
open Catalog
set_option autoImplicit false

def reports (p : Person) (n w s : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ (s ↔ p=«rabbi-yochanan-b-napacha») ∧ (w ↔ (s ↔ ¬n))

theorem invariance (n w s u v : Prop) (x : reports «rabbi-yochanan-b-napacha» n w s) (y : reports «rabbi-shimon-b-lakish» n u v) : (s ↔ ¬v) ∧ (w ↔ ¬u) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold reports at *
  grind

theorem translation (w s u v : Prop) (x : reports «rabbi-yochanan-b-napacha» False w s) (y : reports «rabbi-yochanan-b-napacha» True u v) : (w ↔ ¬u) ∧ (s ↔ v) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold reports at *
  grind

end Talmud.DesertSanctityReversal
