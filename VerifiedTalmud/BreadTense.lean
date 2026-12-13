import VerifiedTalmud.Catalog

namespace Talmud.BreadTense
open Catalog
set_option autoImplicit false

def past (p : Person) (f a : Prop) := p=«rava» ∧ (¬f ∨ a)

theorem disputed (f : Prop) : (past «rava» f True ∧ ¬ past «rava» f False) ↔ f := by
  unfold past at *
  grind

theorem evidence (f a : Prop) (x : ¬ past «rava» f a) : f ∧ ¬a ∧ past «rava» (¬f) a ∧ past «rava» f (¬a) := by
  unfold past at *
  grind

end Talmud.BreadTense
