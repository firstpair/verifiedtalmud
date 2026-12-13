import VerifiedTalmud.Catalog

namespace Talmud.PaschalAcceptance
open Catalog
set_option autoImplicit false

def accepted (p : Person) (s a e : Prop) := p=«rav» ∧ ((s → a) ∧ (e → a))

theorem counter (s a e : Prop) (x : accepted «rav» s a e) (y : s) (z : ¬e) : a ∧ ¬(a → e) := by
  unfold accepted at *
  grind

theorem distinction (s a : Prop) (x : s) : (accepted «rav» s a True ∧ accepted «rav» s a False) ↔ a := by
  unfold accepted at *
  grind

end Talmud.PaschalAcceptance
