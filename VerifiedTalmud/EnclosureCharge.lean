import VerifiedTalmud.Catalog

namespace Talmud.EnclosureCharge
open Catalog
set_option autoImplicit false

def share (p : Person) (closed : Prop) (actual reeds : Nat) (due : Nat) :=
  (closed ∧ ((p = «rav-huna» ∧ due = actual) ∨
    (p = «rav-hiyya-b-rav» ∧ due = reeds))) ∨ (¬closed ∧ due = 0)

theorem different (c : Prop) (a r x y : Nat) (h : share «rav-huna» c a r x)
    (j : share «rav-hiyya-b-rav» c a r y) : x ≠ y ↔ c ∧ a ≠ r := by
  have distinct : «rav-huna» ≠ «rav-hiyya-b-rav» := by decide
  unfold share at *
  grind

theorem recover (c : Prop) (a r x y : Nat) (h : share «rav-huna» c a r x)
    (j : share «rav-hiyya-b-rav» c a r y) (pos : 0 < x+y) :
    c ∧ x = a ∧ y = r := by
  have distinct : «rav-huna» ≠ «rav-hiyya-b-rav» := by decide
  unfold share at *
  grind

end Talmud.EnclosureCharge
