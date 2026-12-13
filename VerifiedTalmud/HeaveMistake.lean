import VerifiedTalmud.Catalog

namespace Talmud.HeaveMistake
open Catalog
set_option autoImplicit false

def whole (p : Person) (e h : Prop) := p=«rav-zera» ∧ (h → e)

theorem challenge (e f : Prop) (x : whole «rav-zera» e f) (a : ¬e) : ¬f ∧ ¬(¬e → f) := by
  unfold whole at *
  grind

theorem independence (e : Prop) : (whole «rav-zera» e True ∧ whole «rav-zera» e False) ↔ e := by
  unfold whole at *
  grind

end Talmud.HeaveMistake
