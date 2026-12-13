import VerifiedTalmud.Catalog

namespace Talmud.StackChallenge
open Catalog
set_option autoImplicit false

def comparison (p : Person) (o d : Prop) := p=«rava» ∧ ((o ∨ d))

theorem stackWitness (o : Prop) : (¬ comparison «rava» o False ∧ comparison «rava» True False) ↔ ¬o := by
  unfold comparison at *
  grind

theorem redundancy (o : Prop) : (comparison «rava» o True ↔ comparison «rava» o False) ↔ o := by
  unfold comparison at *
  grind

end Talmud.StackChallenge
