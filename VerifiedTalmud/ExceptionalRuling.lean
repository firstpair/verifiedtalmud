import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalRuling
open Catalog

/- SOURCE: Ketubot 15a:16–17.
MODELING: Compare a standing one-majority reading of Rav with exceptional permission under an otherwise double-majority test. These are competing reports. -/

def exceptionalRuling (p : Person) (majorities : Nat) (exceptional : Prop) := p=rav ∧ (1≤majorities ∧ (exceptional ∨ 2≤majorities))

theorem criterion (majorities : Nat) : exceptionalRuling rav majorities True ∧ ¬exceptionalRuling rav majorities False ↔ majorities=1 := by
  unfold exceptionalRuling at *
  grind

theorem consequence (majorities : Nat) : (exceptionalRuling rav majorities True ↔ exceptionalRuling rav majorities False) ↔ majorities≠1 := by
  unfold exceptionalRuling at *
  grind

end Talmud.ExceptionalRuling
