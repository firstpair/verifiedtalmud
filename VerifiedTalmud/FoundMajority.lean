import VerifiedTalmud.Catalog

namespace Talmud.FoundMajority
open Catalog
set_option autoImplicit false

def compare (p : Person) (d m c f : Prop) := p=«rabbi-ammi» ∧ ((c ↔ d) ∧ (f ↔ m))

theorem contrast (d m c f : Prop) (x : compare «rabbi-ammi» d m c f) : (¬(c ↔ f) ↔ ¬(d ↔ m)) := by
  unfold compare at *
  grind

theorem transfer (d m c f x z : Prop) (h : compare «rabbi-ammi» d m c f) (k : compare «rabbi-ammi» (¬d) m x z) : (c ↔ ¬x) ∧ (f ↔ z) := by
  unfold compare at *
  grind

end Talmud.FoundMajority
