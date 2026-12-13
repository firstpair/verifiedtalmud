import VerifiedTalmud.Catalog

namespace Talmud.RelianceCredit
open Catalog
set_option autoImplicit false

def collect (p : Person) (f r : Prop) := p=«rabbi-yishmael-b-elisha» ∧ f ∨ p=«rabbi-shimon-b-nannas» ∧ f ∧ r

theorem gap (f r : Prop) : (collect «rabbi-yishmael-b-elisha» f r ∧ ¬collect «rabbi-shimon-b-nannas» f r) ↔ f ∧ ¬r := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-shimon-b-nannas» := by decide
  unfold collect at *
  grind

theorem timing (f r : Prop) (t : ¬r) : ¬collect «rabbi-shimon-b-nannas» f r ∧ (¬collect «rabbi-yishmael-b-elisha» f r ↔ ¬f) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-shimon-b-nannas» := by decide
  unfold collect at *
  grind

end Talmud.RelianceCredit
