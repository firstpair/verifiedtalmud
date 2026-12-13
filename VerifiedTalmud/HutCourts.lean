import VerifiedTalmud.Catalog

namespace Talmud.HutCourts
open Catalog
set_option autoImplicit false

def settled (p : Person) (a b c : Nat) := p=«rav-ashi» ∧ (2≤a ∧ 2≤b ∧ 2≤c)

theorem minimum (a b c : Nat) (h : settled «rav-ashi» a b c) : 6≤a+b+c ∧ (a+b+c=6 ↔ a=b ∧ b=c ∧ c=2) := by
  unfold settled at *
  grind

theorem concentration (n : Nat) (x : n≥6) : ¬settled «rav-ashi» 1 1 (n-2) ∧ settled «rav-ashi» 2 2 (n-4) := by
  unfold settled at *
  grind

end Talmud.HutCourts
