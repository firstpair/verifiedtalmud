import VerifiedTalmud.Catalog

namespace Talmud.MotherDeposit
open Catalog
set_option autoImplicit false

def concealed (p : Person) (w m c b : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((b → ¬w ∧ ¬m ∧ ¬c))

theorem finality (w m c b : Prop) (x : concealed «rabbi-yishmael-b-elisha» w m c b) : (w ∨ m ∨ c → ¬b) ∧ (b → ¬m) := by
  unfold concealed at *
  grind

theorem opening (w m c : Prop) : (concealed «rabbi-yishmael-b-elisha» w m c True ↔ ¬(w ∨ m ∨ c)) ∧ concealed «rabbi-yishmael-b-elisha» w m c False := by
  unfold concealed at *
  grind

end Talmud.MotherDeposit
