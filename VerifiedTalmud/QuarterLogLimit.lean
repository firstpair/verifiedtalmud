import VerifiedTalmud.Catalog

namespace Talmud.QuarterLogLimit
open Catalog

/- SOURCE: Menachot 104a:3.
MODELING: Take Yose son of Yehuda’s stated threshold as inclusive for Beit Hillel, with other conditions fixed. Contrast the unrestricted reading of impurity and the other school’s purity ruling. -/

def qualifies (p : Person) (amount : Nat) (quarter : Nat) := p=«rabbi-yose-b-yehudah» ∧ quarter≤amount

theorem lastInsufficientUnit (amount : Nat) (quarter : Nat) : ¬qualifies «rabbi-yose-b-yehudah» amount quarter ∧ qualifies «rabbi-yose-b-yehudah» (amount+1) quarter ↔ amount+1=quarter := by
  unfold qualifies at *
  grind

theorem jointShortfalls (amount : Nat) (quarter : Nat) : ¬qualifies «rabbi-yose-b-yehudah» amount quarter → ∀ n : Nat, ¬qualifies «rabbi-yose-b-yehudah» n quarter → (qualifies «rabbi-yose-b-yehudah» (amount+n) quarter ↔ quarter-amount≤n) := by
  unfold qualifies at *
  grind

end Talmud.QuarterLogLimit
