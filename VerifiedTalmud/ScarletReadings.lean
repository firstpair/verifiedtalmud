import VerifiedTalmud.Catalog

namespace Talmud.ScarletReadings
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:5:3.
MODELING: Compare Judah bar Pazi’s first and second occasions with the sages’ age comparison. Follow Hebrew wool in the final clause despite English snow. Test compatibility only if snow and wool are distinct classifications of the same case. -/

def snow (p : Person) (first : Prop) := p=«rabbi-yehudah-b-pazi» ∧ first
def compatible (p : Person) (first : Prop) (sins years : Nat) :=
 sins=years → ¬snow p first

theorem conflict (f : Prop) (s y : Nat) : ¬compatible «rabbi-yehudah-b-pazi» f s y ↔ f ∧ s=y := by
  unfold compatible snow; grind

theorem second (f : Prop) (n : Nat) : compatible «rabbi-yehudah-b-pazi» f n n ↔ ¬f := by
  unfold compatible snow; grind

end Talmud.ScarletReadings
