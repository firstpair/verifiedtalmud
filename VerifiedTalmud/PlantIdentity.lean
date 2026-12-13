import VerifiedTalmud.Catalog

namespace Talmud.PlantIdentity
open Catalog

/- SOURCE: Niddah 62a:6–7.
MODELING: Yehuda’s identification of borit as a kind of ahal. Require a rooted kind and at least two varieties to account for separate listing. No modern botanical identification. -/

def fits (p : Person) (rooted : Prop) (varieties : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (rooted ∧ 2≤varieties)

theorem criterion (rooted : Prop) (varieties : Nat) : fits «rav-yehudah-b-yechezkel» rooted (varieties+1) ∧ ¬fits «rav-yehudah-b-yechezkel» rooted varieties ↔ rooted ∧ varieties=1 := by
  unfold fits at *
  grind

theorem consequence (rooted : Prop) (varieties : Nat) : ¬fits «rav-yehudah-b-yechezkel» rooted varieties ↔ ¬rooted ∨ varieties≤1 := by
  unfold fits at *
  grind

end Talmud.PlantIdentity
