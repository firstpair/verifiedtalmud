import VerifiedTalmud.Catalog

namespace Talmud.TitheDoughPublic
open Catalog
set_option autoImplicit false

def dough (p : Person) (j m s : Prop) := p=«rav-chisda» ∧ (¬m ∧ (s ↔ j))

theorem diagnose (j m s : Prop) (x : dough «rav-chisda» j m s) : (¬(s ↔ m) ↔ j) ∧ (m → s) := by
  unfold dough at *
  grind

theorem travel (j m s : Prop) (x : dough «rav-chisda» j m s) : dough «rav-chisda» (¬j) m (¬s) ∧ ¬dough «rav-chisda» (¬j) m s := by
  unfold dough at *
  grind

end Talmud.TitheDoughPublic
