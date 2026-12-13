import VerifiedTalmud.Catalog

namespace Talmud.CourtSpacing
open Catalog
set_option autoImplicit false

def appointments (p : Person) (a b c w : Nat) := p=«rav-chisda» ∧ (b=a+3 ∧ c=b+4 ∧ w=c+1)

theorem elapsed (a b c w : Nat) (x : appointments «rav-chisda» a b c w) : w=a+8 ∧ c=a+7 ∧ w=b+5 := by
  unfold appointments at *
  grind

theorem backward (a b c w d e f : Nat) (x : appointments «rav-chisda» a b c w) (y : appointments «rav-chisda» d e f w) : a=d ∧ b=e ∧ c=f := by
  unfold appointments at *
  grind

end Talmud.CourtSpacing
