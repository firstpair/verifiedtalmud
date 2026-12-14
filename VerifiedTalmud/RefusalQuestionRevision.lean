import VerifiedTalmud.Catalog

namespace Talmud.RefusalQuestionRevision
open Catalog
set_option autoImplicit false

def objection (p : Person) (h l q : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((h → l) ∧ (q → ¬l))

theorem unnecessary (h l q : Prop) (x : objection «rabbi-yishmael-b-yose» h l q) (k : h) : l ∧ ¬q := by
  unfold objection at *
  grind

theorem constraint (h l q : Prop) (x : objection «rabbi-yishmael-b-yose» h l q) (k : q) : ¬h ∧ ¬l := by
  unfold objection at *
  grind

end Talmud.RefusalQuestionRevision
