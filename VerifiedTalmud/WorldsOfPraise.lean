import VerifiedTalmud.Catalog

namespace Talmud.WorldsOfPraise
open Catalog
set_option autoImplicit false

def songs (p : Person) (a b c d e : Nat) := p=«king-david» ∧ (0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e)

theorem minimum (a b c d e : Nat) (h : songs «king-david» a b c d e) : 5≤a+b+c+d+e ∧ (a+b+c+d+e=5 → a=b ∧ b=c ∧ c=d ∧ d=e) := by
  unfold songs at *
  grind

theorem extra (a b c d e : Nat) (h : songs «king-david» a b c d e) : 5<a+b+c+d+e ↔ 1<a ∨ 1<b ∨ 1<c ∨ 1<d ∨ 1<e := by
  unfold songs at *
  grind

end Talmud.WorldsOfPraise
