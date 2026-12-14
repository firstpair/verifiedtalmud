import VerifiedTalmud.Catalog

namespace Talmud.TwoShorterForms
open Catalog
set_option autoImplicit false

def readings (p : Person) (m f a b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((m ∨ f) ∧ (m ∧ ¬f → a) ∧ (f ∧ ¬m → b))

theorem dual (m f a b : Prop) (x : readings «rabbi-shimon-b-lakish» m f a b) (h : ¬a) (k : ¬b) : m ∧ f := by
  unfold readings at *
  grind

theorem single (m f a b : Prop) (x : readings «rabbi-shimon-b-lakish» m f a b) (k : ¬m) : f ∧ b := by
  unfold readings at *
  grind

end Talmud.TwoShorterForms
