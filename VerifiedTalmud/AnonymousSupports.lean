import VerifiedTalmud.Catalog

namespace Talmud.AnonymousSupports
open Catalog
set_option autoImplicit false

def follow (p : Person) (t : Prop) := p=«rabbi-meir» ∧ t ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬t

theorem exclusive (t : Prop) : (follow «rabbi-meir» t ∨ follow «rabbi-yehudah-b-ilai» t) ∧ ¬(follow «rabbi-meir» t ∧ follow «rabbi-yehudah-b-ilai» t) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold follow at *
  grind

theorem inversion (t u : Prop) (x : follow «rabbi-meir» t) (y : follow «rabbi-yehudah-b-ilai» u) : ¬(t ↔ u) ∧ ¬follow «rabbi-yehudah-b-ilai» t ∧ ¬follow «rabbi-meir» u := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold follow at *
  grind

end Talmud.AnonymousSupports
