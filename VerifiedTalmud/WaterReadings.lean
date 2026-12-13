import VerifiedTalmud.Catalog

namespace Talmud.WaterReadings
open Catalog
set_option autoImplicit false

def variants (p : Person) (w i : Prop) := p=«rabbi-akiva» ∧ ¬w ∧ ¬i ∨ p=«rabbi-yishmael-b-elisha» ∧ w ∧ i

theorem mixed (w i : Prop) : (¬variants «rabbi-akiva» w i ∧ ¬variants «rabbi-yishmael-b-elisha» w i) ↔ ¬(w ↔ i) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold variants at *
  grind

theorem recover (w i : Prop) (x : variants «rabbi-akiva» w i ∨ variants «rabbi-yishmael-b-elisha» w i) : (w ↔ variants «rabbi-yishmael-b-elisha» w i) ∧ (¬i ↔ variants «rabbi-akiva» w i) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold variants at *
  grind

end Talmud.WaterReadings
