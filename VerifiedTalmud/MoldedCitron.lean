import VerifiedTalmud.Catalog

namespace Talmud.MoldedCitron
open Catalog
set_option autoImplicit false

def appearance (p : Person) (a r v : Prop) := p=«rava» ∧ ((a → r) ∧ (v ↔ r))

theorem faceted (a r v : Prop) (x : appearance «rava» a r v) (k : ¬a ∧ r) : v ∧ ¬(v → a) := by
  unfold appearance at *
  grind

theorem changing (a r v s w : Prop) (x : appearance «rava» a r v) (y : appearance «rava» a s w) (h : ¬(v ↔ w)) : ¬a ∧ ¬(r ↔ s) := by
  unfold appearance at *
  grind

end Talmud.MoldedCitron
