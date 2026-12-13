import VerifiedTalmud.Catalog

namespace Talmud.PurseStandards
open Catalog
set_option autoImplicit false

def retain (p : Person) (m e : Prop) := (p=«shmuel-(amora)» ∧ ¬(m ∧ e)) ∨ p=«rav-nachman-b-yaakov»

theorem strict (m : Prop) : (retain «shmuel-(amora)» m False ↔ retain «rav-nachman-b-yaakov» m False) ∧ retain «shmuel-(amora)» m False := by
  have distinct : «shmuel-(amora)» ≠ «rav-nachman-b-yaakov» := by decide
  unfold retain at *
  grind

theorem difference (m e : Prop) : (retain «rav-nachman-b-yaakov» m False ∧ ¬ retain «shmuel-(amora)» m e) ↔ m ∧ e := by
  have distinct : «shmuel-(amora)» ≠ «rav-nachman-b-yaakov» := by decide
  unfold retain at *
  grind

end Talmud.PurseStandards
