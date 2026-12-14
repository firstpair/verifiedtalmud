import VerifiedTalmud.Catalog

namespace Talmud.AdjacentReadingChallenge
open Catalog
set_option autoImplicit false

def challenge (p : Person) (t a b : Prop) := p=«rabbah-b-nachmani» ∧ ((b → a) ∧ (a → t) ∧ ¬t)

theorem block (t a b : Prop) (h : challenge «rabbah-b-nachmani» t a b) : ¬b ∧ ¬a := by
  unfold challenge at *
  grind

theorem separation (l b a t : Prop) (h : challenge «rabbah-b-nachmani» t a b) (k : l) (o : Prop) (m : l → b ∨ o) : o ∧ ¬b := by
  unfold challenge at *
  grind

end Talmud.AdjacentReadingChallenge
