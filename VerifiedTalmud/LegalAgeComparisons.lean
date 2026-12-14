import VerifiedTalmud.Catalog

namespace Talmud.LegalAgeComparisons
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n : Nat) := (p=«rav» ∧ 9≤n) ∨ (p=«shmuel-(amora)» ∧ 3≤n)

theorem difference (n : Nat) : (threshold «shmuel-(amora)» n ∧ ¬threshold «rav» n) ↔ 3≤n ∧ n<9 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold threshold at *
  grind

theorem shift (n : Nat) : (threshold «rav» (n+6) ↔ threshold «shmuel-(amora)» n) ∧ (threshold «rav» n → threshold «shmuel-(amora)» n) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold threshold at *
  grind

end Talmud.LegalAgeComparisons
