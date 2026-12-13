import VerifiedTalmud.Catalog

namespace Talmud.PalmAnalogy
open Catalog
set_option autoImplicit false

def fruit (p : Person) (e h t : Prop) := e ∧ (p=«rav-yehudah-b-yechezkel» ∨ p=«shmuel-(amora)» ∧ (h → t))

theorem contrast (e h t : Prop) : fruit «rav-yehudah-b-yechezkel» e h t ∧ ¬fruit «shmuel-(amora)» e h t ↔ e ∧ h ∧ ¬t := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «shmuel-(amora)» := by decide
  unfold fruit at *
  grind

theorem radish (e h t : Prop) (a : fruit «rav-yehudah-b-yechezkel» e h t) (b : h) : (fruit «shmuel-(amora)» e h t ↔ t) ∧ (fruit «shmuel-(amora)» e h (¬t) ↔ ¬t) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «shmuel-(amora)» := by decide
  unfold fruit at *
  grind

end Talmud.PalmAnalogy
