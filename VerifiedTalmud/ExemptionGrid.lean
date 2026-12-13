import VerifiedTalmud.Catalog

namespace Talmud.ExemptionGrid
open Catalog
set_option autoImplicit false

def burden (p : Person) (h s : Prop) (n : Nat) := p=«rava» ∧ ((s ∧ n=40*6) ∨ (¬s ∧ h ∧ n=9) ∨ (¬s ∧ ¬h ∧ n=0))

theorem illness (s : Prop) (a b : Nat) (x : burden «rava» True s a) (y : burden «rava» False s b) : b≤a ∧ (a=b ↔ s) ∧ (¬s → a-b=9) := by
  unfold burden at *
  grind

theorem identify (h s : Prop) (n : Nat) (x : burden «rava» h s n) : (9<n ↔ s) ∧ (n=0 ↔ ¬s ∧ ¬h) := by
  unfold burden at *
  grind

end Talmud.ExemptionGrid
