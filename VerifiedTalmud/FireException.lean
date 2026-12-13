import VerifiedTalmud.Catalog

namespace Talmud.FireException
open Catalog
set_option autoImplicit false

def exceptional (r f a : Prop) := (f ∧ (a → r))

theorem limit (r f a : Prop) (h : exceptional r f a) (k : ¬r) : f ∧ ¬a ∧ ¬(f → a) := by
  unfold exceptional at *
  grind

theorem separate (r f : Prop) : (exceptional r f True ∧ exceptional r f False) ↔ r ∧ f := by
  unfold exceptional at *
  grind

end Talmud.FireException
