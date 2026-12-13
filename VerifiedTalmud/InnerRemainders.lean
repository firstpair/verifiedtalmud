import VerifiedTalmud.Catalog

namespace Talmud.InnerRemainders
open Catalog
set_option autoImplicit false

def consistent (p : Person) (i e a : Prop) := p=«rabbi-nehemiyah» ∧ ((e → i) ∧ (a → ¬e))

theorem relocate (i e a : Prop) (h : consistent «rabbi-nehemiyah» i e a) (x : e) : i ∧ ¬a := by
  unfold consistent at *
  grind

theorem test (i a : Prop) : ((consistent «rabbi-nehemiyah» i True a ∧ consistent «rabbi-nehemiyah» i False a) ↔ i ∧ ¬a) := by
  unfold consistent at *
  grind

end Talmud.InnerRemainders
