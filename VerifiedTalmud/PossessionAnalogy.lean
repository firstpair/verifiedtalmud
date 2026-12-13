import VerifiedTalmud.Catalog

namespace Talmud.PossessionAnalogy
open Catalog
set_option autoImplicit false

def effective (p : Person) (f c : Prop) := p=«rabbi-yudan» ∧ ((f ∧ c) ∨ (¬f ∧ ¬c))

theorem exchange (f c : Prop) (h : effective «rabbi-yudan» f c) : ¬effective «rabbi-yudan» (¬f) c ∧ ¬effective «rabbi-yudan» f (¬c) := by
  unfold effective at *
  grind

theorem paired (f c : Prop) : effective «rabbi-yudan» f c ↔ effective «rabbi-yudan» (¬f) (¬c) := by
  unfold effective at *
  grind

end Talmud.PossessionAnalogy
