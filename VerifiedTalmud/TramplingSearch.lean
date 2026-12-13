import VerifiedTalmud.Catalog

namespace Talmud.TramplingSearch
open Catalog
set_option autoImplicit false

def candidate (p : Person) (t r b : Prop) := p=«rav-pappa» ∧ ((t ∨ r ∨ b) ∧ ¬t ∧ ¬r)

theorem remaining (t r b : Prop) (x : candidate «rav-pappa» t r b) : b ∧ ¬(t ∨ r) := by
  unfold candidate at *
  grind

theorem unresolved (t r b : Prop) (x : candidate «rav-pappa» t r b) : ¬candidate «rav-pappa» t r False ∧ ¬candidate «rav-pappa» t b r := by
  unfold candidate at *
  grind

end Talmud.TramplingSearch
