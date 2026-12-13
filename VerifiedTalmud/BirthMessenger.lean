import VerifiedTalmud.Catalog

namespace Talmud.BirthMessenger
open Catalog
set_option autoImplicit false

def children (sons daughters twins : Nat) := sons + 2*daughters + 3*twins
def news (sons daughters twins : Nat) := 2*sons + daughters + twins

theorem equal (s d t : Nat) : children s d t = news s d t ↔ s = d+2*t := by
  unfold children news at *
  grind

theorem recover (s d t x y z : Nat) (n : s+d+t=x+y+z) (a : children s d t = children x y z)
    (b : news s d t = news x y z) : s=x ∧ d=y ∧ t=z := by
  unfold children news at *
  grind

end Talmud.BirthMessenger
