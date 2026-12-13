import VerifiedTalmud.Catalog

namespace Talmud.SingleInstrument
open Catalog
set_option autoImplicit false

def divide (p : Person) (t a b : Nat) := p=«rabbi-shimon-b-nannas» ∧ (a=b ∧ a+b=t)

theorem parity (t a b : Nat) (x : divide «rabbi-shimon-b-nannas» t a b) : t=2*a ∧ t % 2=0 := by
  unfold divide at *
  grind

theorem unique (t a b c d : Nat) (x : divide «rabbi-shimon-b-nannas» t a b) (y : divide «rabbi-shimon-b-nannas» t c d) : a=c ∧ b=d ∧ (t>0 → 0<a) := by
  unfold divide at *
  grind

end Talmud.SingleInstrument
