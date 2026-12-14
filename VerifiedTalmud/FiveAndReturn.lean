import VerifiedTalmud.Catalog

namespace Talmud.FiveAndReturn
open Catalog
set_option autoImplicit false

def profiles (p : Person) (f r a b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((a ↔ f ∨ r) ∧ (b ↔ f))

theorem separate (f r a b : Prop) (x : profiles «rabbi-yehudah-b-ilai» f r a b) : (a ∧ ¬b ↔ ¬f ∧ r) ∧ (b → a) := by
  unfold profiles at *
  grind

theorem comparison (f r a b : Prop) (x : profiles «rabbi-yehudah-b-ilai» f r a b) (k : ¬f) : ((a ↔ b) ↔ ¬r) ∧ ¬b := by
  unfold profiles at *
  grind

end Talmud.FiveAndReturn
