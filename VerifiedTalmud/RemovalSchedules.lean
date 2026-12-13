import VerifiedTalmud.Catalog

namespace Talmud.RemovalSchedules
open Catalog
set_option autoImplicit false

def comparison (p : Person) (t m a : Prop) := p=«rabbi-meir» ∧ (m ∧ (a ↔ t))

theorem convergence (t m a : Prop) (x : comparison «rabbi-meir» t m a) : (m ↔ a) ↔ t := by
  unfold comparison at *
  grind

theorem incident (t m a : Prop) (x : comparison «rabbi-meir» t m a) (h : ¬a) : ¬t ∧ m := by
  unfold comparison at *
  grind

end Talmud.RemovalSchedules
