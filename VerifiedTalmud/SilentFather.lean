import VerifiedTalmud.Catalog

namespace Talmud.SilentFather
open Catalog
set_option autoImplicit false

def eats (p : Person) (b : Prop) := (p=«rav-huna» ∧ ¬b) ∨ (p=«rav-yirmeyah-b-abba» ∧ b)

theorem ulla : ¬(eats «rav-huna» False → eats «rav-huna» True) ∧ (eats «rav-yirmeyah-b-abba» False → eats «rav-yirmeyah-b-abba» True) := by
  have distinct : «rav-huna» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold eats at *
  grind

theorem cross (b : Prop) : (eats «rav-huna» b ↔ eats «rav-yirmeyah-b-abba» (¬b)) ∧ ¬(eats «rav-huna» b ↔ eats «rav-yirmeyah-b-abba» b) := by
  have distinct : «rav-huna» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold eats at *
  grind

end Talmud.SilentFather
