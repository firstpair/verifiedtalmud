import VerifiedTalmud.Catalog

namespace Talmud.BurialClaim
open Catalog
set_option autoImplicit false

def expenses (p : Person) (f b h y : Prop) := p=«rabbi-haggai» ∧ ((h ↔ f) ∧ (y ↔ b))

theorem dispute (f b h y : Prop) (x : expenses «rabbi-haggai» f b h y) : (¬(h ↔ y) ↔ ¬(f ↔ b)) := by
  unfold expenses at *
  grind

theorem shared (f b : Prop) : (expenses «rabbi-haggai» f b True True ↔ f ∧ b) ∧ (expenses «rabbi-haggai» f b False False ↔ ¬f ∧ ¬b) := by
  unfold expenses at *
  grind

end Talmud.BurialClaim
