import VerifiedTalmud.Catalog

namespace Talmud.MyrtleTips
open Catalog
set_option autoImplicit false

def tops (p : Person) (a b c : Nat) := p=«rav-chisda» ∧ (0<a ∧ 0<b ∧ 0<c)

theorem minimum (a b c : Nat) (h : tops «rav-chisda» a b c) : 3≤a+b+c ∧ (a+b+c=3 → a=b ∧ b=c) := by
  unfold tops at *
  grind

theorem move (a b c : Nat) (h : tops «rav-chisda» a b c) : (tops «rav-chisda» (a-1) (b+1) c ↔ 2≤a) ∧ ¬tops «rav-chisda» 0 (a+b) c := by
  unfold tops at *
  grind

end Talmud.MyrtleTips
