import VerifiedTalmud.Catalog

namespace Talmud.ThickKneading
open Catalog
set_option autoImplicit false

def transmission (p : Person) (r i : Prop) := p=«rav-yirmeyah-b-abba» ∧ r ∧ ¬i ∨ p=«rav» ∧ ¬r ∧ i

theorem roles (r i : Prop) (x : transmission «rav-yirmeyah-b-abba» r i ∨ transmission «rav» r i) : (r ↔ ¬i) ∧ (i ↔ transmission «rav» r i) := by
  have distinct : «rav-yirmeyah-b-abba» ≠ «rav» := by decide
  unfold transmission at *
  grind

theorem exclude (r i : Prop) : (¬transmission «rav-yirmeyah-b-abba» r i ∧ ¬transmission «rav» r i) ↔ (r ↔ i) := by
  have distinct : «rav-yirmeyah-b-abba» ≠ «rav» := by decide
  unfold transmission at *
  grind

end Talmud.ThickKneading
