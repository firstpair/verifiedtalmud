import VerifiedTalmud.Catalog

namespace Talmud.BrineInference
open Catalog
set_option autoImplicit false

def signs (p : Person) (h s a : Prop) := p=«ulla» ∧ ((a → h ∧ s))

theorem block (h s a : Prop) (x : signs «ulla» h s a) (q : ¬(h ↔ s)) : ¬a ∧ (h ↔ ¬s) := by
  unfold signs at *
  grind

theorem limits (h s : Prop) : (signs «ulla» h s True ∧ signs «ulla» h s False) ↔ h ∧ s := by
  unfold signs at *
  grind

end Talmud.BrineInference
