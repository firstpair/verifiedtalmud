import VerifiedTalmud.Catalog

namespace Talmud.SplitGrain
open Catalog
set_option autoImplicit false

def excluded (p : Person) (a z : Prop) := p=«shmuel-(amora)» ∧ a ∨ p=«mar-ukva» ∧ (a ∨ z)

theorem difference (a z : Prop) : excluded «mar-ukva» a z ∧ ¬excluded «shmuel-(amora)» a z ↔ z ∧ ¬a := by
  have distinct : «shmuel-(amora)» ≠ «mar-ukva» := by decide
  unfold excluded at *
  grind

theorem common (a z : Prop) : (excluded «shmuel-(amora)» a z ↔ excluded «mar-ukva» a z) ↔ (z → a) := by
  have distinct : «shmuel-(amora)» ≠ «mar-ukva» := by decide
  unfold excluded at *
  grind

end Talmud.SplitGrain
