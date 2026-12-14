import VerifiedTalmud.Catalog

namespace Talmud.HeightAndTrenches
open Catalog
set_option autoImplicit false

def includes (p : Person) (n : Nat) (h : Prop) := 10≤n ∧ (p=«shmuel-(amora)» ∨ p=«rav» ∧ ¬h)

theorem separate (n : Nat) (h : Prop) : (includes «shmuel-(amora)» n h ∧ ¬includes «rav» n h ↔ 10≤n ∧ h) := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold includes at *
  grind

theorem joint (n : Nat) (h : Prop) : (includes «rav» n h ∧ includes «shmuel-(amora)» n h ↔ 10≤n ∧ ¬h) := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold includes at *
  grind

end Talmud.HeightAndTrenches
