import VerifiedTalmud.Catalog

namespace Talmud.SynchronizedEntry
open Catalog
set_option autoImplicit false

def event (p : Person) (e d b t : Nat) := (p=«rav-pappa» ∧ d≤e ∧ e≤b ∧ t=b) ∨ (p=«mar-b-rav-ashi» ∧ b≤e ∧ e≤d ∧ t=d)

theorem compare (e d b t : Nat) (x : event «rav-pappa» e d b t) : (event «mar-b-rav-ashi» e d b t ↔ e=d ∧ e=b) := by
  have distinct : «rav-pappa» ≠ «mar-b-rav-ashi» := by decide
  unfold event at *
  grind

theorem clock (e d b t : Nat) (x : event «rav-pappa» e d b t ∨ event «mar-b-rav-ashi» e d b t) : e≤t ∧ d≤t ∧ b≤t ∧ (t=d ∨ t=b) := by
  have distinct : «rav-pappa» ≠ «mar-b-rav-ashi» := by decide
  unfold event at *
  grind

end Talmud.SynchronizedEntry
