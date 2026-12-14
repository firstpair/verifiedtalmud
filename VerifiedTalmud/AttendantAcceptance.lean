import VerifiedTalmud.Catalog

namespace Talmud.AttendantAcceptance
open Catalog
set_option autoImplicit false

def terms (p : Person) (a m o v r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (a ∧ (o → m) ∧ (r ↔ o ∨ v))

theorem refusal (a m o v r : Prop) (x : terms «rabbi-yehudah-b-ilai» a m o v r) (y : ¬m) : (r ↔ v) ∧ ¬o ∧ a := by
  unfold terms at *
  grind

theorem optional (a m : Prop) (h : a) : terms «rabbi-yehudah-b-ilai» a m False True True ∧ (terms «rabbi-yehudah-b-ilai» a m True False True ↔ m) := by
  unfold terms at *
  grind

end Talmud.AttendantAcceptance
