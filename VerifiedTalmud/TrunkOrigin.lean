import VerifiedTalmud.Catalog

namespace Talmud.TrunkOrigin
open Catalog
set_option autoImplicit false

def liable (p : Person) (r : Prop) := p=«rabbi-meir» ∨ p=«rabbi-yehudah-b-ilai» ∧ r

theorem test (r : Prop) : liable «rabbi-meir» r ∧ ¬liable «rabbi-yehudah-b-ilai» r ↔ ¬r := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liable at *
  grind

theorem infer (p : Person) (r : Prop) (h : liable p r) (a : ¬r ∨ p≠«rabbi-meir») : (p=«rabbi-yehudah-b-ilai» ↔ r) ∧ (p=«rabbi-meir» ↔ ¬r) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liable at *
  grind

end Talmud.TrunkOrigin
