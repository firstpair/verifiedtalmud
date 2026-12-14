import VerifiedTalmud.Catalog

namespace Talmud.DoublePlatformGap
open Catalog
set_option autoImplicit false

def reduces (p : Person) (l u g : Nat) := p=«rav-bivi-b-abaye» ∧ (4≤l ∨ (l<4 ∧ 4≤u ∧ g<3))

theorem threshold (l u : Nat) : (reduces «rav-bivi-b-abaye» l u 2 ∧ ¬reduces «rav-bivi-b-abaye» l u 3 ↔ l<4 ∧ 4≤u) := by
  unfold reduces at *
  grind

theorem reverse (l u g : Nat) : (reduces «rav-bivi-b-abaye» l u g ∧ ¬reduces «rav-bivi-b-abaye» u l g ↔ 4≤l ∧ u<4 ∧ 3≤g) := by
  unfold reduces at *
  grind

end Talmud.DoublePlatformGap
