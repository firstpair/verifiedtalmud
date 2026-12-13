import VerifiedTalmud.Catalog

namespace Talmud.ThreadIntention
open Catalog
set_option autoImplicit false

def accepts (p : Person) (w : Prop) := p=«rav» ∧ w

theorem split (w : Prop) : accepts «rav» w ∧ ¬accepts «shmuel-(amora)» w ↔ w := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  unfold accepts
  grind

theorem limit (w : Prop) (h : ¬accepts «rav» w) : ¬accepts «shmuel-(amora)» w ∧ ¬w := by
  have a : «rav» ≠ «shmuel-(amora)» := by decide
  unfold accepts at *
  grind

end Talmud.ThreadIntention
