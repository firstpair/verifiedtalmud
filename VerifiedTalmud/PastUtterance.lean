import VerifiedTalmud.Catalog

namespace Talmud.PastUtterance
open Catalog
set_option autoImplicit false

def challenge (p : Person) (a e l : Prop) := p=«rabbi-yirmeyah» ∧ ((a → l) ∧ (e → ¬l))

theorem objection (a e l : Prop) (x : challenge «rabbi-yirmeyah» a e l) : ¬(a ∧ e) ∧ (a → ¬e) := by
  unfold challenge at *
  grind

theorem unresolved (a e : Prop) : (challenge «rabbi-yirmeyah» a e True ∧ challenge «rabbi-yirmeyah» a e False) ↔ ¬a ∧ ¬e := by
  unfold challenge at *
  grind

end Talmud.PastUtterance
