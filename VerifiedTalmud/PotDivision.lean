import VerifiedTalmud.Catalog

namespace Talmud.PotDivision
open Catalog
set_option autoImplicit false

def misuse (p : Person) (a b c d e n : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ n=5)

theorem lower (a b c d e n : Nat) (h : misuse «rabbi-yehoshua-b-hananyah» a b c d e n) : n≤a+b+c+d+e := by
  unfold misuse at *
  grind

theorem repetition (a b c d e n : Nat) (h : misuse «rabbi-yehoshua-b-hananyah» a b c d e n) : n<a+b+c+d+e ↔ 1<a ∨ 1<b ∨ 1<c ∨ 1<d ∨ 1<e := by
  unfold misuse at *
  grind

end Talmud.PotDivision
