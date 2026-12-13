import VerifiedTalmud.Catalog

namespace Talmud.MinorFlow
open Catalog
set_option autoImplicit false

def analog (p : Person) (a j : Prop) := p=«rava» ∧ a ∧ j

theorem gap (a j m : Prop) (h : analog «rava» a j) : ¬(a ∧ m) ↔ ¬m := by
  unfold analog at *
  grind

theorem separate (a j : Prop) : analog «rava» a j ∧ ¬analog «rava» a False ↔ a ∧ j := by
  unfold analog at *
  grind

end Talmud.MinorFlow
