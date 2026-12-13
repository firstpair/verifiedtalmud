import VerifiedTalmud.Catalog

namespace Talmud.WringingStatus
open Catalog
set_option autoImplicit false

def wrung (p : Person) (f r : Prop) := p=«rav» ∧ f ∨ p=«shmuel-(amora)» ∧ f ∧ ¬r

theorem point (f r : Prop) : (wrung «rav» f r ∧ ¬ wrung «shmuel-(amora)» f r) ↔ f ∧ r := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold wrung at *
  grind

theorem inference (f r : Prop) (x : wrung «rav» f r) (h : r) : ¬ wrung «shmuel-(amora)» f r ∧ wrung «shmuel-(amora)» f False := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold wrung at *
  grind

end Talmud.WringingStatus
