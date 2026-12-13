import VerifiedTalmud.Catalog

namespace Talmud.PartialAwareness
open Catalog
set_option autoImplicit false

/-! DISPUTE intervening awareness. MODEL one threshold and two
parts, with all timing and other combining conditions held fixed. -/
def counted (voice : Option Person) (a b threshold : Nat) :=
  threshold ≤ a ∨ threshold ≤ b ∨
    voice = some «rabban-gamliel» ∧ threshold ≤ a+b

theorem divide (a b t : Nat) :
    (counted (some «rabban-gamliel») a b t ∧ ¬counted none a b t) ↔
    a < t ∧ b < t ∧ t ≤ a+b := by
  simp [counted]
  omega

theorem equal_parts (n : Nat) :
    (counted (some «rabban-gamliel») n n (2*n) ∧ ¬counted none n n (2*n)) ↔ 0 < n := by
  rw [divide]
  omega

theorem split_range (t first : Nat) :
    (counted (some «rabban-gamliel») first (t-first) t ∧
      ¬counted none first (t-first) t) ↔ 0 < first ∧ first < t := by
  rw [divide]
  omega

end Talmud.PartialAwareness
