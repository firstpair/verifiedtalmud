import VerifiedTalmud.Catalog

namespace Talmud.LabanPossession
open Catalog
set_option autoImplicit false

def claim (p : Person) (l f a : Prop) := p=«rabbah-b-nachmani» ∧ ((l → f) ∧ ¬f ∧ (¬l → a))

theorem origin (l f a : Prop) (x : claim «rabbah-b-nachmani» l f a) : ¬l ∧ a := by
  unfold claim at *
  grind

theorem reject (l f a : Prop) (x : claim «rabbah-b-nachmani» l f a) : ¬claim «rabbah-b-nachmani» True f a ∧ ¬claim «rabbah-b-nachmani» l f False ∧ ¬f := by
  unfold claim at *
  grind

end Talmud.LabanPossession
