import VerifiedTalmud.Catalog

namespace Talmud.ReceiptSuspension
open Catalog
set_option autoImplicit false

def disposal (p : Person) (r f c t : Prop) := p=«rav-hama» ∧ ((c → ¬r) ∧ (t → ¬f))

theorem suspension (r f c t : Prop) (h : disposal «rav-hama» r f c t) (x : r ∧ f) : ¬c ∧ ¬t := by
  unfold disposal at *
  grind

theorem distinct (r f : Prop) : (∀ c t, disposal «rav-hama» r f c t → ¬c ∧ ¬t) ↔ r ∧ f := by
  unfold disposal at *
  constructor
  · intro a
    have b := a True False
    have d := a False True
    grind
  · grind

end Talmud.ReceiptSuspension
