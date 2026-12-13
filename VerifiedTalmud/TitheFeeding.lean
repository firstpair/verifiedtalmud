import VerifiedTalmud.Catalog

namespace Talmud.TitheFeeding
open Catalog
set_option autoImplicit false

def feed (p : Person) (o f e : Prop) := (p=«rabbi-meir» ∧ ¬o ∨ p=«rabbi-yehudah-b-ilai» ∧ o) ∧ (f ↔ o) ∧ e

theorem contrast (o f e : Prop) (h : feed «rabbi-meir» o f e) : feed «rabbi-yehudah-b-ilai» (¬o) (¬f) e ∧ ¬feed «rabbi-yehudah-b-ilai» o f e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold feed at *
  grind

theorem limit (o f e : Prop) (h : feed «rabbi-meir» o f e) : ¬(e → f) ∧ ¬(e → o) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold feed at *
  grind

end Talmud.TitheFeeding
