import VerifiedTalmud.Catalog

namespace Talmud.SaplingYearCredit
open Catalog
set_option autoImplicit false

def credit (p : Person) (y r : Nat) := p=«rabbi-yonah» ∧ (y≤3 ∧ y+r=3)

theorem remaining (y r : Nat) (h : credit «rabbi-yonah» y r) : (r<3 ↔ 0<y) ∧ (r=0 ↔ y=3) := by
  unfold credit at *
  grind

theorem compare (y r z s : Nat) (h : credit «rabbi-yonah» y r) (k : credit «rabbi-yonah» z s) (l : y<z) : s<r ∧ r-s=z-y := by
  unfold credit at *
  grind

end Talmud.SaplingYearCredit
