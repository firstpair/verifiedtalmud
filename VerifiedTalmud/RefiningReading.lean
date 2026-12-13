import VerifiedTalmud.Catalog

namespace Talmud.RefiningReading
open Catalog
set_option autoImplicit false

def compare (p : Person) (d l f : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((l ↔ d) ∧ (f ↔ d))

theorem parallel (d l f : Prop) (x : compare «rabbi-yehoshua-b-levi» d l f) : l ↔ f := by
  unfold compare at *
  grind

theorem different (d e l f : Prop) (h : compare «rabbi-yehoshua-b-levi» d l f) (k : compare «rabbi-yehoshua-b-levi» e f l) : d ↔ e := by
  unfold compare at *
  grind

end Talmud.RefiningReading
