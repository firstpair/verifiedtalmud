import VerifiedTalmud.Catalog

namespace Talmud.EstablishedGround
open Catalog
set_option autoImplicit false

def exception (p : Person) (c e : Prop) := p=«rav-ashi» ∧ (c ∧ e)

theorem screen (c e : Prop) : (c ∧ ¬ exception «rav-ashi» c e) ↔ c ∧ ¬e := by
  unfold exception at *
  grind

theorem vary (c e f : Prop) (x : exception «rav-ashi» c e) (y : ¬ exception «rav-ashi» c f) : e ∧ ¬f ∧ ¬ exception «rav-ashi» False e := by
  unfold exception at *
  grind

end Talmud.EstablishedGround
