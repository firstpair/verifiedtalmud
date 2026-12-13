import VerifiedTalmud.Catalog

namespace Talmud.MourningNotation
open Catalog
set_option autoImplicit false

def restrictions (p : Person) (e f b : Prop) := p=«rabbi-meir» ∧ (f ∧ (b ↔ e))

theorem difference (e f b : Prop) (x : restrictions «rabbi-meir» e f b) : (f ∧ ¬b ↔ ¬e) ∧ (b → f) := by
  unfold restrictions at *
  grind

theorem common (f : Prop) : (restrictions «rabbi-meir» True f True ∧ restrictions «rabbi-meir» False f False) ↔ f := by
  unfold restrictions at *
  grind

end Talmud.MourningNotation
