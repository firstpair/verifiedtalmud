import VerifiedTalmud.Catalog

namespace Talmud.PerfumeExemption
open Catalog
set_option autoImplicit false

def cases (p : Person) (ordinary bouquet flask : Nat) :=
  ordinary + if p = «rabbi-meir» then bouquet + flask else 0

theorem absence (a b c : Nat) (q : Person) (h : q ≠ «rabbi-meir») :
    cases «rabbi-meir» a b c = cases q a b c ↔ b = 0 ∧ c = 0 := by
  unfold cases at *
  grind

theorem concealed (a b c : Nat) (q : Person) :
    cases «rabbi-meir» a (b+1) c = cases «rabbi-meir» a b (c+1) ∧
    cases q a (b+1) c = cases q a b (c+1) := by
  unfold cases at *
  grind

end Talmud.PerfumeExemption
