import VerifiedTalmud.Catalog

namespace Talmud.ChestEscapeGrounds
open Catalog
set_option autoImplicit false

def rebuttal (p : Person) (h s b u : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((u ↔ ¬(h ∨ s) ∨ b))

theorem joint (h s b u : Prop) (x : rebuttal «rabbi-yose-b-chalafta» h s b u) : (¬u ↔ (h ∨ s) ∧ ¬b) := by
  unfold rebuttal at *
  grind

theorem independent (h s : Prop) : (rebuttal «rabbi-yose-b-chalafta» h s True True ∧ rebuttal «rabbi-yose-b-chalafta» h s False False) ↔ h ∨ s := by
  unfold rebuttal at *
  grind

end Talmud.ChestEscapeGrounds
