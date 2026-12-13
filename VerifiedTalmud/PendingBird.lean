import VerifiedTalmud.Catalog

namespace Talmud.PendingBird
open Catalog
set_option autoImplicit false

def offering (p : Person) (e u r : Prop) := p=«rav-ashi» ∧ ((r ↔ e ∨ ¬u))

theorem persistence (e u r : Prop) (x : offering «rav-ashi» e u r) (q : u) : (r ↔ e) ∧ (¬r → ¬e) := by
  unfold offering at *
  grind

theorem bound (e r : Prop) : (offering «rav-ashi» e True r ∧ offering «rav-ashi» e False r) ↔ e ∧ r := by
  unfold offering at *
  grind

end Talmud.PendingBird
