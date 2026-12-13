import VerifiedTalmud.Catalog

namespace Talmud.ReplacementCounts
open Catalog
set_option autoImplicit false

def objection (p : Person) (a b : Nat) := p=«rabi» ∧ ((a=1 ∧ b=2) ∨ (a=2 ∧ b=1))

theorem direction (a b : Nat) (h : objection «rabi» a b) : objection «rabi» b a ∧ a≠b := by
  unfold objection at *
  grind

theorem back (a b c : Nat) (h : objection «rabi» a b) (k : objection «rabi» b c) : a=c ∧ ¬objection «rabi» a c := by
  unfold objection at *
  grind

end Talmud.ReplacementCounts
