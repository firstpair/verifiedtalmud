import VerifiedTalmud.Catalog

namespace Talmud.GudgadaReply
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w t i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (w ∧ (t → i))

theorem challenge (w t i : Prop) (x : analogy «rabbi-yehudah-b-ilai» w t i) (y : ¬i) : ¬t ∧ ¬(w → t) := by
  unfold analogy at *
  grind

theorem openIssue (i : Prop) : (analogy «rabbi-yehudah-b-ilai» True True i ∧ analogy «rabbi-yehudah-b-ilai» True False i) ↔ i := by
  unfold analogy at *
  grind

end Talmud.GudgadaReply
