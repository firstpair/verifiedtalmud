import VerifiedTalmud.Catalog

namespace Talmud.ChangedPresumption
open Catalog
set_option autoImplicit false

def mother (p : Person) (l m : Prop) := p=«rav-zera» ∧ (m ↔ l) ∨ p=«rabbah-b-nachmani» ∧ ¬m

theorem earlier (l m : Prop) : mother «rav-zera» l m ∧ mother «rabbah-b-nachmani» l m ↔ ¬l ∧ ¬m := by
  have distinct : «rav-zera» ≠ «rabbah-b-nachmani» := by decide
  unfold mother at *
  grind

theorem reversal (l m : Prop) (x : mother «rav-zera» l m) : mother «rav-zera» (¬l) (¬m) ∧ (¬mother «rabbah-b-nachmani» l m ↔ l) := by
  have distinct : «rav-zera» ≠ «rabbah-b-nachmani» := by decide
  unfold mother at *
  grind

end Talmud.ChangedPresumption
