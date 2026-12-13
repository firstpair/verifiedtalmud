import VerifiedTalmud.Catalog

namespace Talmud.JourneyInterval
open Catalog
set_option autoImplicit false

def relies (p : Person) (e d t : Nat) := p=«rabbi-shimon-b-lakish» ∧ (e+d<t)

theorem remaining (e d t : Nat) (x : e<t) : relies «rabbi-shimon-b-lakish» e d t ↔ d<t-e := by
  unfold relies at *
  grind

theorem shift (e d t k : Nat) (h : k≤d) : relies «rabbi-shimon-b-lakish» (e+k) (d-k) t ↔ relies «rabbi-shimon-b-lakish» e d t := by
  unfold relies at *
  grind

end Talmud.JourneyInterval
