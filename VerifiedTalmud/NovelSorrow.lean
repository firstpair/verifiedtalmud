import VerifiedTalmud.Catalog

namespace Talmud.NovelSorrow
open Catalog
set_option autoImplicit false

def scope (p : Person) (n t : Prop) := (p=«rav» ∧ n ∧ t) ∨ (p=«rabbi-yochanan-b-napacha» ∧ n)

theorem difference (n t : Prop) : (scope «rabbi-yochanan-b-napacha» n t ∧ ¬ scope «rav» n t) ↔ n ∧ ¬t := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

theorem prior (n t : Prop) : (scope «rav» n t ∨ scope «rabbi-yochanan-b-napacha» n t) ↔ n := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

end Talmud.NovelSorrow
