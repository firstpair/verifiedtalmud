import VerifiedTalmud.Catalog

namespace Talmud.AuntDerivations
open Catalog
set_option autoImplicit false

def covered (p : Person) (f m a b : Prop) := p=«rabbi-abahu» ∧ ((f → a) ∧ (m → b))

theorem oneSide (f m : Prop) : (covered «rabbi-abahu» f m True False ∧ ¬covered «rabbi-abahu» f m False True) ↔ f ∧ ¬m := by
  unfold covered at *
  grind

theorem both (f m : Prop) : (∀ a b, covered «rabbi-abahu» f m a b → a ∧ b) ↔ f ∧ m := by
  unfold covered
  constructor
  · intro h
    exact h f m ⟨rfl, id, id⟩
  · grind

end Talmud.AuntDerivations
