import VerifiedTalmud.Catalog

namespace Talmud.SharedReed
open Catalog
set_option autoImplicit false

def reed (p : Person) (n t : Nat) (a b : Prop) := p=«rav-ashi» ∧ (0<t ∧ (a ↔ t≤n) ∧ (b ↔ 2*t≤n))

theorem test (n t : Nat) (a b : Prop) (x : reed «rav-ashi» n t a b) : (a ∧ ¬b ↔ t≤n ∧ n<2*t) ∧ (b → a) := by
  unfold reed at *
  grind

theorem counter (t : Nat) (h : 0<t) : reed «rav-ashi» (2*t) t True True ∧ reed «rav-ashi» t t True False := by
  unfold reed at *
  grind

end Talmud.SharedReed
