import VerifiedTalmud.Catalog

namespace Talmud.BloodComparison
open Catalog
set_option autoImplicit false

def comparison (s f : Prop) := (s → f)

theorem reject (s f : Prop) (h : comparison s f) (v : ¬f) : ¬s ∧ ¬comparison True f := by
  unfold comparison at *
  grind

theorem limit (s f z : Prop) (h : comparison s f) (v : ¬f) (a : s ∨ z) : z ∧ ¬s := by
  unfold comparison at *
  grind

end Talmud.BloodComparison
