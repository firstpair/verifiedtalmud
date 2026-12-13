import VerifiedTalmud.Catalog

namespace Talmud.NehemiahMajority
open Catalog
set_option autoImplicit false

def beats (p : Person) (laterReading validFirst : Prop) (women : Nat) :=
  p = «rabbi-nehemiyah» ∧ 1 < women ∧ ¬(laterReading ∧ validFirst)

theorem gap (v : Prop) (n : Nat) :
    beats «rabbi-nehemiyah» False v n ∧ ¬beats «rabbi-nehemiyah» True v n ↔ v ∧ 2 ≤ n := by
  unfold beats at *
  grind

theorem stable (n k : Nat) (h : 2 ≤ n) (r v : Prop) :
    beats «rabbi-nehemiyah» r v (n+k) ↔ beats «rabbi-nehemiyah» r v n := by
  unfold beats at *
  grind

end Talmud.NehemiahMajority
