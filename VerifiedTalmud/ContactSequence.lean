import VerifiedTalmud.Catalog

namespace Talmud.ContactSequence
open Catalog
set_option autoImplicit false

def degrees (p : Person) (m f : Nat) := p=«rabbi-yochanan-b-napacha» ∧ m=1 ∧ f=2 ∨ p=«rabbi-shimon-b-lakish» ∧ m=1 ∧ f=m

theorem distinction (m f : Nat) (h : degrees «rabbi-yochanan-b-napacha» m f ∨ degrees «rabbi-shimon-b-lakish» m f) : m≤f ∧ f≤m+1 ∧ (m=f ↔ degrees «rabbi-shimon-b-lakish» m f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold degrees at *
  grind

theorem test (m f : Nat) (h : degrees «rabbi-yochanan-b-napacha» m f ∨ degrees «rabbi-shimon-b-lakish» m f) : (m+f=3 ↔ degrees «rabbi-yochanan-b-napacha» m f) ∧ (f=1 ↔ m+f=2) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold degrees at *
  grind

end Talmud.ContactSequence
