import VerifiedTalmud.Catalog

namespace Talmud.CourtyardDesign
open Catalog
set_option autoImplicit false

def ornament (p : Person) (a n : Nat) (o : Prop) := p=«rav-chisda» ∧ (n<2*a ∧ o)

theorem border (a n : Nat) (o : Prop) : (¬ornament «rav-chisda» a n o ∧ ornament «rav-chisda» (a+1) n o) ↔ o ∧ 2*a≤n ∧ n<2*a+2 := by
  unfold ornament at *
  grind

theorem intent (a n : Nat) : (ornament «rav-chisda» a n True ∧ ¬ornament «rav-chisda» a n False) ↔ n<2*a := by
  unfold ornament at *
  grind

end Talmud.CourtyardDesign
