import VerifiedTalmud.Catalog

namespace Talmud.NightBeforeAcceptance
open Catalog
set_option autoImplicit false

def thresholds (n d t : Nat) (c a : Prop) := (n<d ∧ (c ↔ n≤t) ∧ (a ↔ d≤t))

theorem interval (n d t : Nat) (c a : Prop) (x : thresholds n d t c a) : (a → c) ∧ (c ∧ ¬a ↔ n≤t ∧ t<d) := by
  unfold thresholds at *
  grind

theorem waiting (n d t : Nat) (c a : Prop) (x : thresholds n d t c a) (k : c) (l : ¬a) : 0<d-t ∧ d-t≤d-n := by
  unfold thresholds at *
  grind

end Talmud.NightBeforeAcceptance
