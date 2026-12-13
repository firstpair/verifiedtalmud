import VerifiedTalmud.Catalog

namespace Talmud.AvinaSandal
open Catalog
set_option autoImplicit false

def permitted (p : Person) (curved : Prop) (count : Nat) :=
  (p = «rav-ashi» ∧ count ≤ 7) ∨
  ((p = «rebbi-abba-b-bizna» ∨ p = «rabbi-yose-b-chanina») ∧ curved)

theorem shape (c : Prop) (n : Nat) :
    permitted «rebbi-abba-b-bizna» c n ∧ ¬permitted «rav-ashi» False n ↔ c ∧ 8 ≤ n := by
  simp [permitted,show «rebbi-abba-b-bizna» ≠ «rav-ashi» by decide]
  omega

theorem reports (c : Prop) (n : Nat) :
    permitted «rebbi-abba-b-bizna» c n ↔ permitted «rabbi-yose-b-chanina» c n := by
  simp [permitted,show «rebbi-abba-b-bizna» ≠ «rav-ashi» by decide,
    show «rabbi-yose-b-chanina» ≠ «rav-ashi» by decide]

end Talmud.AvinaSandal
