import VerifiedTalmud.Catalog

namespace Talmud.ScrollReader
open Catalog
set_option autoImplicit false

def reading (p : Person) (d s x : Nat) (m r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (d≤x ∧ d≤s ∧ (m → r))

theorem window (d s x : Nat) (m : Prop) (h : d≤s) : (reading «rabbi-yehudah-b-ilai» d s x m True ∧ x<s) ↔ d≤x ∧ x<s := by
  unfold reading at *
  grind

theorem child (d s x : Nat) (m : Prop) (h : d≤s) : (reading «rabbi-yehudah-b-ilai» d s x m True ∧ ¬reading «rabbi-yehudah-b-ilai» d s x m False) ↔ m ∧ d≤x := by
  unfold reading at *
  grind

end Talmud.ScrollReader
