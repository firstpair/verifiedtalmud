import VerifiedTalmud.Catalog

namespace Talmud.ElderFilters
open Catalog
set_option autoImplicit false

def scope (p : Person) (k f d b : Prop) := (p=«rabbi-meir» ∧ k ∧ f) ∨ (p=«rabbi-yehudah-b-ilai» ∧ d ∧ b)

theorem overlap (k f d b : Prop) : (scope «rabbi-meir» k f d b ∧ scope «rabbi-yehudah-b-ilai» k f d b) ↔ (k ∧ d) ∧ (f ∧ b) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold scope at *
  grind

theorem gap (k f d b : Prop) (x : scope «rabbi-yehudah-b-ilai» k f d b) : (¬scope «rabbi-meir» k f d b ↔ ¬k ∨ ¬f) ∧ scope «rabbi-yehudah-b-ilai» False False d b := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold scope at *
  grind

end Talmud.ElderFilters
