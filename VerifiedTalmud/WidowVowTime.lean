import VerifiedTalmud.Catalog

namespace Talmud.WidowVowTime
open Catalog
set_option autoImplicit false

def available (p : Person) (v m : Nat) := p=«rav-huna» ∧ v<m

theorem delay (v m k : Nat) (h : available «rav-huna» v m) : available «rav-huna» (v+k) m ↔ k<m-v := by
  unfold available at *
  grind

theorem later (v m k : Nat) (h : available «rav-huna» v m) : available «rav-huna» v (m+k) ∧ ¬available «rav-huna» m v := by
  unfold available at *
  grind

end Talmud.WidowVowTime
