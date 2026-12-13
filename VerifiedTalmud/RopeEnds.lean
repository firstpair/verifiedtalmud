import VerifiedTalmud.Catalog

namespace Talmud.RopeEnds
open Catalog
set_option autoImplicit false

def rear (p : Person) (d l : Prop) := (p=«rabbi-akiva» ∧ d) ∨ (p=«rabbi-meir» ∧ l)

theorem separate (d l : Prop) : (rear «rabbi-akiva» d l ∧ ¬rear «rabbi-meir» d l) ↔ d ∧ ¬l := by
  have distinct : «rabbi-akiva» ≠ «rabbi-meir» := by decide
  unfold rear at *
  grind

theorem convergence (d l : Prop) : (rear «rabbi-akiva» d l ↔ rear «rabbi-meir» d l) ↔ (d ↔ l) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-meir» := by decide
  unfold rear at *
  grind

end Talmud.RopeEnds
