import VerifiedTalmud.Catalog

namespace Talmud.ResidueFurrows
open Catalog
set_option autoImplicit false

/- One bet seah, positive scale q representing a quarter-kav. -/
def cleared (p : Person) (q before removed : Nat) :=
  p = «abba-shaul» ∧ removed ≤ before ∧ before-removed < q

theorem least (q n r : Nat) (h : 0<q) :
    cleared «abba-shaul» q n r ↔ n+1-q ≤ r ∧ r ≤ n := by
  simp [cleared]
  omega

theorem equality_fails (q n : Nat) (h : 0<q) (k : q≤n) :
    ¬cleared «abba-shaul» q n (n-q) ∧ cleared «abba-shaul» q n (n-q+1) := by
  simp [cleared]
  omega

end Talmud.ResidueFurrows
