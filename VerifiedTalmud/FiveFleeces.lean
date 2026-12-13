import VerifiedTalmud.Catalog

namespace Talmud.FiveFleeces
open Catalog
set_option autoImplicit false

def fleece (p : Person) (n : Nat) := if p=«rav» then 150≤5*n else 150≤n

theorem compare (n : Nat) : (fleece «rav» n ∧ ¬fleece «rabbi-dosa-b-harkinas» n) ↔ 30≤n ∧ n<150 := by
  have h : «rabbi-dosa-b-harkinas» ≠ «rav» := by decide
  simp [fleece,h]
  omega

theorem ratio (n : Nat) : fleece «rav» n ↔ fleece «rabbi-dosa-b-harkinas» (5*n) := by
  have h : «rabbi-dosa-b-harkinas» ≠ «rav» := by decide
  simp [fleece,h]

end Talmud.FiveFleeces
