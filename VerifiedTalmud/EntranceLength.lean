import VerifiedTalmud.Catalog

namespace Talmud.EntranceLength
open Catalog
set_option autoImplicit false

def depth (p : Person) (h d u : Nat) := 10≤h+d ∧ (p=«rav-yosef-b-chiyya» ∧ 4≤u ∨ p=«abaye» ∧ 24≤u)

theorem gap (h d u : Nat) : (depth «rav-yosef-b-chiyya» h d u ∧ ¬depth «abaye» h d u) ↔ 10≤h+d ∧ 4≤u ∧ u<24 := by
  have distinct : «rav-yosef-b-chiyya» ≠ «abaye» := by decide
  unfold depth at *
  grind

theorem work (h d u : Nat) (x : depth «rav-yosef-b-chiyya» h d u) (n : Nat) : depth «abaye» h d (u+n) ↔ 24-u≤n := by
  have distinct : «rav-yosef-b-chiyya» ≠ «abaye» := by decide
  unfold depth at *
  grind

end Talmud.EntranceLength
