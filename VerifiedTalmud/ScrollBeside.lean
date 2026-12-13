import VerifiedTalmud.Catalog

namespace Talmud.ScrollBeside
open Catalog
set_option autoImplicit false

def location (p : Person) (i b : Prop) := p=«rabbi-meir» ∧ i ∧ ¬b ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬i ∧ ¬b

theorem common (i b : Prop) (h : location «rabbi-meir» i b ∨ location «rabbi-yehudah-b-ilai» i b) : ¬b ∧ (location «rabbi-meir» i b ↔ i) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold location at *
  grind

theorem ambiguity (b : Prop) : (location «rabbi-meir» True b ∧ location «rabbi-yehudah-b-ilai» False b) ↔ ¬b := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold location at *
  grind

end Talmud.ScrollBeside
