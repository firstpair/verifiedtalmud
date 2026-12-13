import VerifiedTalmud.Catalog

namespace Talmud.PaymentGrounds
open Catalog
set_option autoImplicit false

def payment (p : Person) (r k : Prop) := p=«rabbi-nehunya-b-hakanah» ∧ r ∨ p=«rabbi-shimon-b-menasya» ∧ ¬k

theorem divide (r : Prop) : (payment «rabbi-nehunya-b-hakanah» r True ∧ ¬payment «rabbi-shimon-b-menasya» r True) ↔ r := by
  have distinct : «rabbi-nehunya-b-hakanah» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold payment at *
  grind

theorem agreement (r k : Prop) (x : k) : (payment «rabbi-nehunya-b-hakanah» r k ↔ payment «rabbi-shimon-b-menasya» r k) ↔ ¬r := by
  have distinct : «rabbi-nehunya-b-hakanah» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold payment at *
  grind

end Talmud.PaymentGrounds
