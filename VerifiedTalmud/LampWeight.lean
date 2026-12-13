import VerifiedTalmud.Catalog

namespace Talmud.LampWeight
open Catalog

/- SOURCE: Shabbat 121b:11.
MODELING: Zeira asks whether the lamp permission extends beyond one hand. Compare only the one- and two-hand hypotheses, leaving the answer open. -/

def lampWeight (p : Person) (hands : Nat) (extended : Prop) := p=«rav-zera» ∧ (0<hands ∧ (hands≤1 ∨ (extended ∧ hands≤2)))

theorem criterion (hands : Nat) : lampWeight «rav-zera» hands True ∧ ¬lampWeight «rav-zera» hands False ↔ hands=2 := by
  unfold lampWeight at *
  grind

theorem consequence (hands : Nat) : lampWeight «rav-zera» hands True ∧ lampWeight «rav-zera» hands False ↔ hands=1 := by
  unfold lampWeight at *
  grind

end Talmud.LampWeight
