import VerifiedTalmud.Catalog

namespace Talmud.BasketVolume
open Catalog

/- SOURCE: Chagigah 22a:5–6.
MODELING: For Rava’s divided bath count whole seah. Test whether either partition contains the required volume in one place. Other conditions remain fixed. -/

def enough (p : Person) (a b : Nat) := p=rava ∧ (40≤a ∨ 40≤b)

theorem bound (a b : Nat) (h : a+b≥79) : enough rava a b := by
  unfold enough at *
  grind

theorem edge (a b : Nat) (h : a+b=78) : ¬enough rava a b ↔ a=b := by
  unfold enough at *
  grind

end Talmud.BasketVolume
