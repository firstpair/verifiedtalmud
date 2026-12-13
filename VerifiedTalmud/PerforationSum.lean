import VerifiedTalmud.Catalog

namespace Talmud.PerforationSum
open Catalog
set_option autoImplicit false

def major (p : Person) (a b c : Nat) := p=«rav» ∧ 2*(a+b)>c

theorem margin (a b c : Nat) : major «rav» a b c ↔ c-2*a<2*b ∨ c<2*a := by
  unfold major at *
  grind

theorem tie (a b c : Nat) (x : 2*(a+b)=c) : ¬major «rav» a b c ∧ major «rav» (a+1) b c := by
  unfold major at *
  grind

end Talmud.PerforationSum
