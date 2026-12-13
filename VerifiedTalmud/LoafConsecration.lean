import VerifiedTalmud.Catalog

namespace Talmud.LoafConsecration
open Catalog
set_option autoImplicit false

def blemish (p : Person) (e c : Prop) := p=«rabbi-meir» ∧ (c ↔ e) ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬c

theorem difference (e c : Prop) : blemish «rabbi-meir» e c ∧ ¬blemish «rabbi-yehudah-b-ilai» e c ↔ e ∧ c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold blemish at *
  grind

theorem common (e c : Prop) : blemish «rabbi-meir» e c ∧ blemish «rabbi-yehudah-b-ilai» e c ↔ ¬e ∧ ¬c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold blemish at *
  grind

end Talmud.LoafConsecration
