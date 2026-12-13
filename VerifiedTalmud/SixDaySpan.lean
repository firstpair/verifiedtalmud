import VerifiedTalmud.Catalog

namespace Talmud.SixDaySpan
open Catalog
set_option autoImplicit false

def consecutive (p : Person) (a b c d e f : Nat) := p=«rav-ashi» ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f=a+5

theorem packed (a b c d e f : Nat) (h : consecutive «rav-ashi» a b c d e f) : b=a+1 ∧ c=a+2 ∧ d=a+3 ∧ e=a+4 := by
  unfold consecutive at *
  grind

theorem gap (a b c d e f : Nat) (h : consecutive «rav-ashi» a b c d e f) (n : Nat) : consecutive «rav-ashi» a b c (d+n) (e+n) (f+n) ↔ n=0 := by
  unfold consecutive at *
  grind

end Talmud.SixDaySpan
