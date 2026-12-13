import VerifiedTalmud.Catalog

namespace Talmud.WageReports
open Catalog
set_option autoImplicit false

def attribution (p : Person) (d : Prop) := (p=«rabbi-shimon-b-lakish» ∧ d) ∨ (p=«rabbi-yose-b-chanina» ∧ ¬d)

theorem assignment (d : Prop) (x : attribution «rabbi-shimon-b-lakish» d) : attribution «rabbi-yose-b-chanina» (¬d) ∧ ¬attribution «rabbi-yose-b-chanina» d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yose-b-chanina» := by decide
  unfold attribution at *
  grind

theorem unique (d g : Prop) (x : attribution «rabbi-shimon-b-lakish» d) (y : attribution «rabbi-yose-b-chanina» g) : (d ↔ ¬g) ∧ ¬(d ↔ g) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yose-b-chanina» := by decide
  unfold attribution at *
  grind

end Talmud.WageReports
