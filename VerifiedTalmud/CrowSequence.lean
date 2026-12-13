import VerifiedTalmud.Catalog

namespace Talmud.CrowSequence
open Catalog
set_option autoImplicit false

def order (p : Person) (r h : Nat) (d : Prop) := p=«rav» ∧ (r≠h ∧ (d ↔ r<h))

theorem diagnosis (r h : Nat) (d : Prop) (x : order «rav» r h d) : (¬d ↔ h<r) ∧ (order «rav» h r (¬d)) := by
  unfold order at *
  grind

theorem loss (r h : Nat) (d : Prop) (x : order «rav» r h d) : ¬order «rav» h r d ∧ order «rav» (r+1) (h+1) d := by
  unfold order at *
  grind

end Talmud.CrowSequence
