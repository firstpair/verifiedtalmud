import VerifiedTalmud.Catalog

namespace Talmud.BowlAndLoss
open Catalog
set_option autoImplicit false

def parable (p : Person) (l c : Prop) := (p=«issi-b-yehudah» ∧ l ∧ c) ∨ (p=«rabbi-elazar-b-azaryah» ∧ ¬l ∧ ¬c)

theorem link (l c : Prop) (h : parable «issi-b-yehudah» l c ∨ parable «rabbi-elazar-b-azaryah» l c) : (l ↔ c) ∧ (¬l ↔ parable «rabbi-elazar-b-azaryah» l c) := by
  have distinct : «issi-b-yehudah» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold parable at *
  grind

theorem incompatible (l c : Prop) (h : l≠c) : ¬parable «issi-b-yehudah» l c ∧ ¬parable «rabbi-elazar-b-azaryah» l c := by
  have distinct : «issi-b-yehudah» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold parable at *
  grind

end Talmud.BowlAndLoss
