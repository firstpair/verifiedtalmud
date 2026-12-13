import VerifiedTalmud.Catalog

namespace Talmud.GuardedOx
open Catalog
set_option autoImplicit false

def liable (p : Person) (f e : Prop) := ¬e ∧ (p=«rabbi-meir» ∨ ¬f)

theorem split (f e : Prop) : (liable «rabbi-meir» f e ∧ ¬liable «rabbi-yehudah-b-ilai» f e) ↔ f ∧ ¬e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liable at *
  grind

theorem failure (f : Prop) (h : ¬liable «rabbi-meir» f False) : False := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liable at *
  grind

end Talmud.GuardedOx
