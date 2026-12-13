import VerifiedTalmud.Catalog

namespace Talmud.OutwardPiety
open Catalog
set_option autoImplicit false

def warning (p : Person) (a d r : Prop) := p=«yannai» ∧ (a ∧ d ∧ r)

theorem appearance (a : Prop) (h : a) : warning «yannai» a True True ∧ ¬warning «yannai» a False True := by
  unfold warning at *
  grind

theorem missing (a d r : Prop) (x : ¬warning «yannai» a d r) (y : a) (z : r) : ¬d := by
  unfold warning at *
  grind

end Talmud.OutwardPiety
