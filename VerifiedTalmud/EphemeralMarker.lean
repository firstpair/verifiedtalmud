import VerifiedTalmud.Catalog

namespace Talmud.EphemeralMarker
open Catalog
set_option autoImplicit false

def exposure (p : Person) (d t : Nat) := p=«rebbi-justus-b-shunem» ∧ (t<d)

theorem finite (d t : Nat) (h : exposure «rebbi-justus-b-shunem» d t) : t+1≤d ∧ ¬exposure «rebbi-justus-b-shunem» d (t+d) := by
  unfold exposure at *
  grind

theorem overhang (d t : Nat) (h : d≤t) : ¬exposure «rebbi-justus-b-shunem» d t ∧ ∀ k : Nat, ¬exposure «rebbi-justus-b-shunem» d (t+k) := by
  unfold exposure at *
  grind

end Talmud.EphemeralMarker
