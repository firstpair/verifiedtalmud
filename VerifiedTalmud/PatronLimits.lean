import VerifiedTalmud.Catalog

namespace Talmud.PatronLimits
open Catalog
set_option autoImplicit false

def patron (p : Person) (a h r : Prop) := p=«moses» ∧ (a ∧ h ∧ (h → ¬r))

theorem contrast (a h r : Prop) (x : patron «moses» a h r) : ¬r ∧ ¬(a → r) := by
  unfold patron at *
  grind

theorem attribution (a h r d : Prop) (x : patron «moses» a h r) (y : r ∨ d) : d ∧ ¬(r ∧ d) := by
  unfold patron at *
  grind

end Talmud.PatronLimits
