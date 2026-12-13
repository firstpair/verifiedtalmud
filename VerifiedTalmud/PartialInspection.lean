import VerifiedTalmud.Catalog

namespace Talmud.PartialInspection
open Catalog
set_option autoImplicit false

def assured (p : Person) (w m b : Prop) := p=«rabbi-ammi» ∧ (w ∧ ¬m ∧ ¬b)

theorem missing (w m b : Prop) (h : ¬m) (x : ¬b) : (¬assured «rabbi-ammi» w m b ↔ ¬w) := by
  unfold assured at *
  grind

theorem contrast (w m b : Prop) : (assured «rabbi-ammi» w m False ∧ ¬assured «rabbi-ammi» w m b) ↔ w ∧ ¬m ∧ b := by
  unfold assured at *
  grind

end Talmud.PartialInspection
