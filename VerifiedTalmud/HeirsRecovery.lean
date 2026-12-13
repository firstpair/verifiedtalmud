import VerifiedTalmud.Catalog

namespace Talmud.HeirsRecovery
open Catalog
set_option autoImplicit false

def recover (p : Person) (a b x : Nat) := p=«rabbi-natan-habavli» ∧ x≤a ∧ x≤b

theorem bound (a b x : Nat) : recover «rabbi-natan-habavli» a b x ↔ x≤min a b := by
  unfold recover at *
  grind

theorem equal (a b x : Nat) (h : recover «rabbi-natan-habavli» a b x) : (a-x=0 ∧ b-x=0) ↔ a=b ∧ b=x := by
  unfold recover at *
  grind

end Talmud.HeirsRecovery
