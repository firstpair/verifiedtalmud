import VerifiedTalmud.Catalog

namespace Talmud.GatheringIntent
open Catalog
set_option autoImplicit false

def prohibit (p : Person) (a t : Prop) := p=«rava» ∧ (a ∨ t)

theorem grapes (a t : Prop) (k : ¬a) : prohibit «rava» a t ↔ t := by
  unfold prohibit at *
  grind

theorem diagnostic (a t : Prop) (h : prohibit «rava» a t) (k : ¬prohibit «rava» a False) : t ∧ ¬a := by
  unfold prohibit at *
  grind

end Talmud.GatheringIntent
