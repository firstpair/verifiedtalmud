import VerifiedTalmud.Catalog

namespace Talmud.PosthumousMajority
open Catalog
set_option autoImplicit false

def effect (p : Person) (v t m : Prop) := p=«mar-b-rav-ashi» ∧ (v ∧ t ∨ ¬v ∧ m)

theorem contrast (t m : Prop) : (effect «mar-b-rav-ashi» True t m ↔ effect «mar-b-rav-ashi» False t m) ↔ (t ↔ m) := by
  unfold effect at *
  grind

theorem separation (t : Prop) : (effect «mar-b-rav-ashi» False t True ∧ ¬ effect «mar-b-rav-ashi» True t True) ↔ ¬t := by
  unfold effect at *
  grind

end Talmud.PosthumousMajority
