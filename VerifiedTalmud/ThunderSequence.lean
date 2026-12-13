import VerifiedTalmud.Catalog

namespace Talmud.ThunderSequence
open Catalog
set_option autoImplicit false

def order (p : Person) (l t r : Nat) := p=«rav-aha-b-yaakov» ∧ (l<t ∧ t<r)

theorem gap (l t r : Nat) (x : order «rav-aha-b-yaakov» l t r) : l+2≤r ∧ ¬order «rav-aha-b-yaakov» l r t := by
  unfold order at *
  grind

theorem pinpoint (l t r : Nat) (x : order «rav-aha-b-yaakov» l t r) (h : r=l+2) : t=l+1 := by
  unfold order at *
  grind

end Talmud.ThunderSequence
