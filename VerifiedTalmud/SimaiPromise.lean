import VerifiedTalmud.Catalog

namespace Talmud.SimaiPromise
open Catalog
set_option autoImplicit false

def grant (p : Person) (z r f : Prop) := p=«rebbi-simai» ∧ ((z → f) ∧ (f → r))

theorem future (z r f : Prop) (h : grant «rebbi-simai» z r f) (a : z) : f ∧ r := by
  unfold grant at *
  grind

theorem weaker : grant «rebbi-simai» False False False ∧ ¬grant «rebbi-simai» True False False := by
  unfold grant at *
  grind

end Talmud.SimaiPromise
