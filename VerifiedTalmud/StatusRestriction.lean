import VerifiedTalmud.Catalog

namespace Talmud.StatusRestriction
open Catalog
set_option autoImplicit false

def restriction (p : Person) (a b : Prop) := (p=«shmuel-(amora)» ∨ p=«rabbi-yochanan-b-napacha») ∧ ¬a ∧ ¬b

theorem shared (a b : Prop) (x : restriction «shmuel-(amora)» a b) : restriction «rabbi-yochanan-b-napacha» a b ∧ ¬(¬a → b) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold restriction at *
  grind

theorem exhaustive (a b : Prop) (x : a ∨ b) : ¬restriction «shmuel-(amora)» a b ∧ ¬restriction «rabbi-yochanan-b-napacha» a b := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold restriction at *
  grind

end Talmud.StatusRestriction
