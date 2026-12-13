import VerifiedTalmud.Catalog

namespace Talmud.DefilementCount
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d t c : Prop) := p=«rabbi-yishmael-b-elisha» ∧ d ∧ (d ∧ t → c)

theorem applyCase (d t c : Prop) (x : analogy «rabbi-yishmael-b-elisha» d t c) (a : t) : c ∧ ¬analogy «rabbi-yishmael-b-elisha» d t (¬c) := by
  unfold analogy at *
  grind

theorem needed (d t : Prop) : analogy «rabbi-yishmael-b-elisha» d t True ∧ analogy «rabbi-yishmael-b-elisha» d t False ↔ d ∧ ¬t := by
  unfold analogy at *
  grind

end Talmud.DefilementCount
