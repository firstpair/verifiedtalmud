import VerifiedTalmud.Catalog

namespace Talmud.SpokenBlessings
open Catalog
set_option autoImplicit false

def spoken (p : Person) (r : Prop) := p=«rabbi-yehudah-b-ilai» ∨ p=«rabbi-meir» ∧ r

theorem gap (r : Prop) : (spoken «rabbi-yehudah-b-ilai» r ∧ ¬spoken «rabbi-meir» r) ↔ ¬r := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold spoken at *
  grind

theorem paired (r s : Prop) (x : r ↔ ¬s) : (spoken «rabbi-meir» r ↔ ¬spoken «rabbi-meir» s) ∧ (spoken «rabbi-yehudah-b-ilai» r ∧ spoken «rabbi-yehudah-b-ilai» s) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold spoken at *
  grind

end Talmud.SpokenBlessings
