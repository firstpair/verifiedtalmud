import VerifiedTalmud.Catalog

namespace Talmud.ClassificationVote
open Catalog
set_option autoImplicit false

def position (p : Person) (e c : Prop) := (p=«rava» ∧ e ∧ c) ∨ (p=«rav-sheshet» ∧ ¬e ∧ ¬c)

theorem classify (e c : Prop) : (position «rava» e c ∨ position «rav-sheshet» e c) ↔ (e ↔ c) := by
  have distinct : «rava» ≠ «rav-sheshet» := by decide
  unfold position at *
  grind

theorem separate (e c : Prop) (x : position «rava» e c ∨ position «rav-sheshet» e c) : (position «rava» e c ↔ c) ∧ (position «rav-sheshet» e c ↔ ¬e) := by
  have distinct : «rava» ≠ «rav-sheshet» := by decide
  unfold position at *
  grind

end Talmud.ClassificationVote
