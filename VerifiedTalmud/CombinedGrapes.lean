import VerifiedTalmud.Catalog

namespace Talmud.CombinedGrapes
open Catalog
set_option autoImplicit false

def joins (p : Person) (a b s : Nat) (i t : Prop) := p=«rabbi-akiva» ∧ (a+b≥s ∧ (i ∨ t))

theorem sequential (a b s : Nat) : (joins «rabbi-akiva» a b s True False ∧ ¬ joins «rabbi-akiva» a b s False False) ↔ s≤a+b := by
  unfold joins at *
  grind

theorem threshold (a b s : Nat) (x : a<s) (i : Prop) : joins «rabbi-akiva» a b s i True ↔ s-a≤b := by
  unfold joins at *
  grind

end Talmud.CombinedGrapes
