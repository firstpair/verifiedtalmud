import VerifiedTalmud.Catalog

namespace Talmud.StumbleChain
open Catalog
set_option autoImplicit false

def liable (p : Person) (first ownBody victimBody revised : Prop) :=
  p = «rava» ∧ (first ∨ ((revised ∧ victimBody) ∨ (¬revised ∧ ownBody)))

theorem split (f a b : Prop) :
    (liable «rava» f a b False ↔ liable «rava» f a b True) ↔ f ∨ (a ↔ b) := by
  unfold liable at *
  grind

theorem test (f a b : Prop) :
    (liable «rava» f a b False ∧ ¬liable «rava» f a b True) ↔ ¬f ∧ a ∧ ¬b := by
  unfold liable at *
  grind

end Talmud.StumbleChain
