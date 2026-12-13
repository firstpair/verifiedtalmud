import VerifiedTalmud.Catalog

namespace Talmud.WorkshopVersion
open Catalog
set_option autoImplicit false

def version (p : Person) (f a b : Prop) := p=«rav-pappa» ∧ (¬a ∧ (b ↔ f))

theorem scope (f a b : Prop) (x : version «rav-pappa» f a b) : (a ↔ b) ↔ ¬f := by
  unfold version at *
  grind

theorem evidence (f a b : Prop) (x : version «rav-pappa» f a b) : version «rav-pappa» (¬f) a (¬b) ∧ (b → ¬a ∧ f) := by
  unfold version at *
  grind

end Talmud.WorkshopVersion
