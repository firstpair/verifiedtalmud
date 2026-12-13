import VerifiedTalmud.Catalog

namespace Talmud.EtrogTransitions
open Catalog
set_option autoImplicit false

def crossing (p : Person) (f b t : Prop) := p=«rabbah-b-nachmani» ∧ ((b ↔ f) ∧ ¬t)

theorem classify (f b t : Prop) (h : crossing «rabbah-b-nachmani» f b t) : (¬b ∧ ¬t) ↔ ¬f := by
  unfold crossing at *
  grind

theorem objection : crossing «rabbah-b-nachmani» False False False ∧ crossing «rabbah-b-nachmani» True True False := by
  unfold crossing at *
  grind

end Talmud.EtrogTransitions
