import VerifiedTalmud.Catalog

namespace Talmud.AdmittedPayment
open Catalog
set_option autoImplicit false

def reduced (p : Person) (f b q : Nat) := p=«rav-zera» ∧ b>0 ∧ b+q=f

theorem payment (f b q : Nat) (x : reduced «rav-zera» f b q) : q<f ∧ f-q=b := by
  unfold reduced at *
  grind

theorem ambiguity (f b q : Nat) (x : reduced «rav-zera» f b q) : ¬reduced «rav-zera» q 0 q ∧ (q+q=f ↔ b=q) := by
  unfold reduced at *
  grind

end Talmud.AdmittedPayment
