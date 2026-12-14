import VerifiedTalmud.Catalog

namespace Talmud.ThreeVerseSeries
open Catalog

/- SOURCE: Rosh Hashanah 32a:16.
MODELING: Use the ordinary minimum and the explicit three-each sufficiency report. Extend sufficiency upward conditionally. Do not infer failure under the latter below three. -/

def standard (kings : Nat) (memory : Nat) (calls : Nat) := 10≤kings ∧ 10≤memory ∧ 10≤calls

def enough (p : Person) (kings : Nat) (memory : Nat) (calls : Nat) := p=«rabbi-yohanan-b-nuri» ∧ 3≤kings ∧ 3≤memory ∧ 3≤calls

theorem minimumTotal (kings : Nat) (memory : Nat) (calls : Nat) : enough «rabbi-yohanan-b-nuri» kings memory calls → 9≤kings+memory+calls ∧ (kings+memory+calls=9 ↔ kings=3 ∧ memory=3 ∧ calls=3) := by
  unfold enough at *
  grind

theorem redistribution (kings : Nat) (memory : Nat) (calls : Nat) : kings+memory+calls=30 → (standard kings memory calls ↔ kings=10 ∧ memory=10 ∧ calls=10) ∧ enough «rabbi-yohanan-b-nuri» 9 10 11 ∧ ¬standard 9 10 11 := by
  unfold standard enough at *
  grind

end Talmud.ThreeVerseSeries
