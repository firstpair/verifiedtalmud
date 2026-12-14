import VerifiedTalmud.Catalog

namespace Talmud.CrustSideTest
open Catalog
set_option autoImplicit false

def timely (p : Person) (o d : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (o<d)

theorem dispute (o f d : Nat) (k : o≤f) : (timely «rabbi-eliezer-b-hyrcanus» o d ↔ ¬(timely «rabbi-eliezer-b-hyrcanus» f d)) ↔ o<d ∧ d≤f := by
  unfold timely at *
  grind

theorem delay (o d t : Nat) (x : timely «rabbi-eliezer-b-hyrcanus» o d) : timely «rabbi-eliezer-b-hyrcanus» (o+t) d ↔ t<d-o := by
  unfold timely at *
  grind

end Talmud.CrustSideTest
