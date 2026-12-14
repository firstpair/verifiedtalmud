import VerifiedTalmud.Catalog

namespace Talmud.TwoPremiseExplanation
open Catalog
set_option autoImplicit false

def argument (p : Person) (m c : Prop) := p=«rabbah-b-nachmani» ∧ (m ∧ c)

theorem first (m c : Prop) : (¬argument «rabbah-b-nachmani» m c ∧ argument «rabbah-b-nachmani» True c) ↔ ¬m ∧ c := by
  unfold argument at *
  grind

theorem second (m c : Prop) : (¬argument «rabbah-b-nachmani» m c ∧ argument «rabbah-b-nachmani» m True) ↔ m ∧ ¬c := by
  unfold argument at *
  grind

end Talmud.TwoPremiseExplanation
