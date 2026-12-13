import VerifiedTalmud.Catalog

namespace Talmud.DoubleTransmission
open Catalog
set_option autoImplicit false

def liability (p : Person) (v c : Prop) := p=«rav» ∧ v ∧ c ∨ p=«shmuel-(amora)» ∧ ¬v ∧ ¬c

theorem dispute (v w c d : Prop) (a : liability «rav» v c) (b : liability «shmuel-(amora)» w d) : ¬(v ↔ w) ∧ ¬(c ↔ d) ∧ ((v ↔ d) ↔ (c ↔ w)) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold liability at *
  grind

theorem missing (v c : Prop) (x : v) (y : ¬c) : ¬ liability «rav» v c ∧ ¬ liability «shmuel-(amora)» v c ∧ liability «rav» v v ∧ liability «shmuel-(amora)» c c := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold liability at *
  grind

end Talmud.DoubleTransmission
