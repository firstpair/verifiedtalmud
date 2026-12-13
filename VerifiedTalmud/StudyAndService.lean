import VerifiedTalmud.Catalog

namespace Talmud.StudyAndService
open Catalog
set_option autoImplicit false

def gap (p : Person) (r m s : Prop) := p=«rav-huna» ∧ (r ∧ m ∧ ¬s)

theorem reading (r m s : Prop) (x : gap «rav-huna» r m s) : ¬(r ∧ m → s) ∧ ¬ gap «rav-huna» r m True := by
  unfold gap at *
  grind

theorem scope (r m s : Prop) (x : ¬s) : ¬ gap «rav-huna» r m s ↔ ¬r ∨ ¬m := by
  unfold gap at *
  grind

end Talmud.StudyAndService
