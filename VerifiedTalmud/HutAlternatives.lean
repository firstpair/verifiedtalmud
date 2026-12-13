import VerifiedTalmud.Catalog

namespace Talmud.HutAlternatives
open Catalog
set_option autoImplicit false

def available (p : Person) (f o : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (f ∨ o)

theorem counter (f o : Prop) : (available «rabbi-yehudah-b-ilai» f o ∧ ¬f) ↔ o ∧ ¬f := by
  unfold available at *
  grind

theorem shortage (f o : Prop) (x : ¬available «rabbi-yehudah-b-ilai» f o) : ¬f ∧ ¬o ∧ available «rabbi-yehudah-b-ilai» f True := by
  unfold available at *
  grind

end Talmud.HutAlternatives
