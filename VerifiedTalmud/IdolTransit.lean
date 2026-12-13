import VerifiedTalmud.Catalog

namespace Talmud.IdolTransit
open Catalog
set_option autoImplicit false

def analogy (p : Person) (n c i : Prop) := p=«rabbi-akiva» ∧ ((n ∧ c → i))

theorem test (n c i : Prop) (x : analogy «rabbi-akiva» n c i) (y : n) (z : ¬i) : ¬c := by
  unfold analogy at *
  grind

theorem touch (n t c : Prop) (x : n) (y : c) (z : ¬t) : ¬analogy «rabbi-akiva» n c (t ∧ c) ∧ analogy «rabbi-akiva» n c c := by
  unfold analogy at *
  grind

end Talmud.IdolTransit
