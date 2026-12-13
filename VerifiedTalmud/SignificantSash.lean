import VerifiedTalmud.Catalog

namespace Talmud.SignificantSash
open Catalog
set_option autoImplicit false

def interposes (p : Person) (a b : Nat) (s : Prop) := p=«rav-chisda» ∧ ((3≤a ∧ 3≤b) ∨ s)

theorem exception (a b : Nat) : (interposes «rav-chisda» a b True ∧ ¬interposes «rav-chisda» a b False) ↔ a<3 ∨ b<3 := by
  unfold interposes at *
  grind

theorem border (a b : Nat) (h : ¬interposes «rav-chisda» a b False) (k : interposes «rav-chisda» (a+1) (b+1) False) : a=2 ∨ b=2 := by
  unfold interposes at *
  grind

end Talmud.SignificantSash
