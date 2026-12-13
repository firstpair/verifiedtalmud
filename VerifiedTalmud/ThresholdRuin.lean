import VerifiedTalmud.Catalog

namespace Talmud.ThresholdRuin
open Catalog
set_option autoImplicit false

def begins (p : Person) (g a b : Nat) := p=«rav-ashi» ∧ (g≤a ∧ g≤b)

theorem either (g a b t : Nat) (h : begins «rav-ashi» g a b) (k : a≤t ∨ b≤t) : g≤t := by
  unfold begins at *
  grind

theorem first (g a b : Nat) (h : begins «rav-ashi» g a b) (k : a<b) : g<b ∧ ¬ begins «rav-ashi» b g a := by
  unfold begins at *
  grind

end Talmud.ThresholdRuin
