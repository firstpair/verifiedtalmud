import VerifiedTalmud.Catalog

namespace Talmud.AddedNaziriteDay
open Catalog
set_option autoImplicit false

def second (p : Person) (d : Nat) := d≤1 ∧ (p=«shmuel-(amora)» ∨ p=«rav-huna» ∧ 0<d)

theorem gap (d : Nat) : second «shmuel-(amora)» d ∧ ¬second «rav-huna» d ↔ d=0 := by
  have distinct : «shmuel-(amora)» ≠ «rav-huna» := by decide
  unfold second at *
  grind

theorem joint (d : Nat) : second «shmuel-(amora)» d ∧ second «rav-huna» d ↔ d=1 := by
  have distinct : «shmuel-(amora)» ≠ «rav-huna» := by decide
  unfold second at *
  grind

end Talmud.AddedNaziriteDay
