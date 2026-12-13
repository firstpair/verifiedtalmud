import VerifiedTalmud.Catalog

namespace Talmud.CountingHeadings
open Catalog
set_option autoImplicit false

def headings (p : Person) (s o : Nat) := p=«rav-bivi-b-abaye» ∧ (s+1=36 ∧ o=s+2)

theorem split (s o : Nat) (x : headings «rav-bivi-b-abaye» s o) : s=35 ∧ o=37 ∧ o-36=1 := by
  unfold headings at *
  grind

theorem compensate (s o k : Nat) (x : headings «rav-bivi-b-abaye» s o) : (o-k=36 ↔ k=1) ∧ (s+k=36 ↔ k=1) := by
  unfold headings at *
  grind

end Talmud.CountingHeadings
