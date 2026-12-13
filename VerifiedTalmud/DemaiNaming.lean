import VerifiedTalmud.Catalog

namespace Talmud.DemaiNaming
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (named previous : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ (named ∨ previous)

theorem reliance (named previous : Prop) :
    sufficient «rabbi-eliezer-b-hyrcanus» named previous ∧ ¬named ↔ previous ∧ ¬named := by
  unfold sufficient
  grind

theorem uniform (named : Prop) :
    (∀ previous : Prop, sufficient «rabbi-eliezer-b-hyrcanus» named previous) ↔ named := by
  constructor
  · intro h
    exact (h False).2.resolve_right id
  · intro h _
    exact ⟨rfl,Or.inl h⟩

end Talmud.DemaiNaming
