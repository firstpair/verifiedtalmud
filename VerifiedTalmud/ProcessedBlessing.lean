import VerifiedTalmud.Catalog

namespace Talmud.ProcessedBlessing
open Catalog
set_option autoImplicit false

def counter (p : Person) (c b g : Prop) := p=«rav-zera» ∧ (c ∧ ¬b ∧ g)

theorem challenge (c b g : Prop) (x : counter «rav-zera» c b g) : ¬(c → ¬g) ∧ ¬(g → b) := by
  unfold counter at *
  grind

theorem passover (c b g : Prop) (x : counter «rav-zera» c b g) (f : Prop) (h : f → b) : ¬f ∧ ¬(g → f) := by
  unfold counter at *
  grind

end Talmud.ProcessedBlessing
