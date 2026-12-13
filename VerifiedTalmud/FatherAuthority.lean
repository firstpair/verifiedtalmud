import VerifiedTalmud.Catalog

namespace Talmud.FatherAuthority
open Catalog
set_option autoImplicit false

def identify (p : Person) (m n : Prop) := p=«rav-ashi» ∧ m ∧ n

theorem specific (m n : Prop) (h : m) : ¬identify «rav-ashi» m n ↔ ¬n := by
  unfold identify at *
  grind

theorem scope (m n : Prop) (h : identify «rav-ashi» m n) : n ∧ ¬identify «rav-ashi» False n ∧ ¬identify «rav-ashi» m False := by
  unfold identify at *
  grind

end Talmud.FatherAuthority
