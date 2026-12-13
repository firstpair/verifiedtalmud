import VerifiedTalmud.Catalog

namespace Talmud.NegativeExceptions
open Catalog
set_option autoImplicit false

def included (p : Person) (a o s c : Prop) := p=«rabbi-yose-hagelili» ∧ (a ∨ o ∨ s ∨ c)

theorem exception (a o s c : Prop) (x : ¬a) (y : included «rabbi-yose-hagelili» a o s c) (z : ¬o ∧ ¬s) : c ∧ ¬included «rabbi-yose-hagelili» a o s False := by
  unfold included at *
  grind

theorem oath (a s c : Prop) : (included «rabbi-yose-hagelili» a True s c ∧ ¬included «rabbi-yose-hagelili» a False s c) ↔ ¬a ∧ ¬s ∧ ¬c := by
  unfold included at *
  grind

end Talmud.NegativeExceptions
