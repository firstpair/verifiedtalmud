import VerifiedTalmud.Catalog

namespace Talmud.CanalAppearance
open Catalog
set_option autoImplicit false

def bar (p : Person) (s a m : Prop) := ¬m ∧ ((p=«rav-zera» ∧ s) ∨ (p=«rebbi-abba-b-rebbi-mamal» ∧ a))

theorem construction (s a m : Prop) : (bar «rebbi-abba-b-rebbi-mamal» s a m ∧ ¬bar «rav-zera» s a m) ↔ ¬s ∧ a ∧ ¬m := by
  have distinct : «rav-zera» ≠ «rebbi-abba-b-rebbi-mamal» := by decide
  unfold bar at *
  grind

theorem agreement (s a : Prop) : (∀ m, bar «rav-zera» s a m ↔ bar «rebbi-abba-b-rebbi-mamal» s a m) ↔ (s ↔ a) := by
  have distinct : «rav-zera» ≠ «rebbi-abba-b-rebbi-mamal» := by decide
  unfold bar at *
  constructor
  · intro h
    have e := h False
    grind
  · grind

end Talmud.CanalAppearance
