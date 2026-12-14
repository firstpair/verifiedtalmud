import VerifiedTalmud.Catalog

namespace Talmud.FourCupRemainders
open Catalog
set_option autoImplicit false

def totals (p : Person) (a b c d s : Nat) := p=«rabbi-elazar-b-shimon» ∧ (s=a+b+c+d)

theorem excess (a b c d s : Nat) (x : totals «rabbi-elazar-b-shimon» a b c d s) : a≤s ∧ (s=a ↔ b=0 ∧ c=0 ∧ d=0) := by
  unfold totals at *
  grind

theorem recover (a b c d s : Nat) (x : totals «rabbi-elazar-b-shimon» a b c d s) : s-a=b+c+d ∧ (a<s ↔ 0<b ∨ 0<c ∨ 0<d) := by
  unfold totals at *
  grind

end Talmud.FourCupRemainders
