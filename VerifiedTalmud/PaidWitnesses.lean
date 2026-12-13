import VerifiedTalmud.Catalog

namespace Talmud.PaidWitnesses
open Catalog
set_option autoImplicit false

def proof (p : Person) (i h : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (i ∧ h)

theorem dispute (i h : Prop) : (i ∧ ¬proof «rabbi-yehudah-b-ilai» i h) ↔ i ∧ ¬h := by
  unfold proof at *
  grind

theorem exclusion (i h : Prop) (x : h → i) : (¬proof «rabbi-yehudah-b-ilai» i h ↔ ¬h) ∧ (proof «rabbi-yehudah-b-ilai» i h → i) := by
  unfold proof at *
  grind

end Talmud.PaidWitnesses
