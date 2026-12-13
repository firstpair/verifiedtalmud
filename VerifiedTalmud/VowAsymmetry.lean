import VerifiedTalmud.Catalog

namespace Talmud.VowAsymmetry
open Catalog
set_option autoImplicit false

def comparison (p : Person) (f a t : Prop) := p=«rabbah-b-nachmani» ∧ ((t ∧ f) ∨ (¬t ∧ ¬f ∧ a))

theorem stronger (a : Prop) : comparison «rabbah-b-nachmani» True a True ∧ ¬comparison «rabbah-b-nachmani» False a True := by
  unfold comparison at *
  grind

theorem reverse (a : Prop) : (comparison «rabbah-b-nachmani» False a False ∧ ¬comparison «rabbah-b-nachmani» True a False) ↔ a := by
  unfold comparison at *
  grind

end Talmud.VowAsymmetry
