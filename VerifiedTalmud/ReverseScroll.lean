import VerifiedTalmud.Catalog

namespace Talmud.ReverseScroll
open Catalog
set_option autoImplicit false

def chronology (p : Person) (a b c d e : Nat) := p=«rabbi-abun-jerusalem» ∧ (a<b ∧ b<c ∧ c<d ∧ d<e)

theorem span (a b c d e : Nat) (x : chronology «rabbi-abun-jerusalem» a b c d e) : a+4≤e ∧ a+2≤c ∧ c+2≤e := by
  unfold chronology at *
  grind

theorem compact (a b c d e : Nat) (x : chronology «rabbi-abun-jerusalem» a b c d e) (y : e=a+4) : b=a+1 ∧ c=a+2 ∧ d=a+3 ∧ ¬ chronology «rabbi-abun-jerusalem» a c b d e := by
  unfold chronology at *
  grind

end Talmud.ReverseScroll
