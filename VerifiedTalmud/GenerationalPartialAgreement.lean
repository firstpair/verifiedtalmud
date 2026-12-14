import VerifiedTalmud.Catalog

namespace Talmud.GenerationalPartialAgreement
open Catalog
set_option autoImplicit false

def excluded (p : Person) (j : Nat) (e : Prop) := p=«rav» ∧ ((j=1 ∨ j=2) ∧ (e ↔ j=1))

theorem distinguish (j k : Nat) (e f : Prop) (x : excluded «rav» j e) (y : excluded «rav» k f) : (¬(e ↔ f) ↔ j≠k) := by
  unfold excluded at *
  grind

theorem comparison (j : Nat) (e : Prop) (x : excluded «rav» j e) : ((e ↔ True) ↔ j=1) ∧ (¬e → j=2) := by
  unfold excluded at *
  grind

end Talmud.GenerationalPartialAgreement
