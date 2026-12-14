import VerifiedTalmud.Catalog

namespace Talmud.UnobservedBetrothal
open Catalog
set_option autoImplicit false

def reading (p : Person) (v s f : Prop) := p=«rava» ∧ ((v ∧ ¬s ∧ ¬f) ∨ (¬v ∧ s ∧ f))

theorem gap (v s f : Prop) (x : reading «rava» v s f) : ¬(s ∧ ¬f) ∧ ¬(¬s ∧ f) := by
  unfold reading at *
  grind

theorem tension (v s f : Prop) (x : reading «rava» v s f) (k : ¬f) : v ∧ ¬s := by
  unfold reading at *
  grind

end Talmud.UnobservedBetrothal
