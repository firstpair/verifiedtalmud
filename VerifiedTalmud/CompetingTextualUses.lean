import VerifiedTalmud.Catalog

namespace Talmud.CompetingTextualUses
open Catalog

/- SOURCE: Ketubot 29b:2–5.
MODELING: Compare the three uses in Pappa's derivation with the challenge from additional textual demands. Assume each independent reading consumes one occurrence. Do not decide whether reuse is possible. -/

def allocation (p : Person) (available : Nat) (reserved : Nat) (extra : Nat) := p=«rav-pappa» ∧ available=3 ∧ reserved+extra≤available ∧ 1≤reserved

theorem expansionCapacity (available : Nat) (reserved : Nat) (extra : Nat) : allocation «rav-pappa» available reserved extra → extra≤2 := by
  unfold allocation at *
  grind

theorem costOfAnotherReading (available : Nat) (reserved : Nat) (extra : Nat) : allocation «rav-pappa» available reserved extra → extra=2 → reserved=1 := by
  unfold allocation at *
  grind

end Talmud.CompetingTextualUses
