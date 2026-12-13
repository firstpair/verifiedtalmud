import VerifiedTalmud.Catalog

namespace Talmud.CoinClasses
open Catalog
set_option autoImplicit false

def asset (p : Person) (n m v a b : Prop) := p=«rabi» ∧ ((a ↔ ¬n) ∧ (b ↔ m ∧ v) ∧ (n → ¬v))

theorem scope (n m v a b : Prop) (h : asset «rabi» n m v a b) : (b → a) ∧ (¬(a ↔ b) ↔ ¬n ∧ (¬m ∨ ¬v)) := by
  unfold asset at *
  grind

theorem test (m v a b : Prop) (h : asset «rabi» False m v a b) (x : v) : (¬b ↔ ¬m) ∧ (a ∧ b ↔ m) := by
  unfold asset at *
  grind

end Talmud.CoinClasses
