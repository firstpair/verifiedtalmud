import VerifiedTalmud.Catalog

namespace Talmud.WitnessMeans
open Catalog
set_option autoImplicit false

def dispute (p : Person) (a w h r : Prop) := p=«rava» ∧ ((h ↔ ¬a ∧ ¬w) ∧ ¬r)

theorem gap (a w h r : Prop) (x : dispute «rava» a w h r) : (h ∧ ¬r) ↔ ¬(a ∨ w) := by
  unfold dispute at *
  grind

theorem insufficiency : dispute «rava» False True False False ∧ dispute «rava» True False False False ∧ dispute «rava» False False True False := by
  unfold dispute at *
  grind

end Talmud.WitnessMeans
