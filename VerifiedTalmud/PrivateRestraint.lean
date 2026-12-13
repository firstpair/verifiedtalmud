import VerifiedTalmud.Catalog

namespace Talmud.PrivateRestraint
open Catalog
set_option autoImplicit false

def choice (p : Person) (t c a : Prop) := p=«rabbi-meir» ∧ ((a ↔ t ∧ c))

theorem difference (t c a : Prop) (x : choice «rabbi-meir» t c a) (h : t) (q : ¬a) : ¬c ∧ ¬(t ↔ a) := by
  unfold choice at *
  grind

theorem evidence (c a : Prop) : (choice «rabbi-meir» True c a ∧ choice «rabbi-meir» False c a) ↔ ¬c ∧ ¬a := by
  unfold choice at *
  grind

end Talmud.PrivateRestraint
