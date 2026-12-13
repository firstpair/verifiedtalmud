import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 23a:2-3. Abaye finds two agreeing witnesses to the prior state and only one to the change, in both directions.
MODEL: Test the two-witness gate alone using conflicting affirmative and negative reports. Keep the same initial state within each case.
-/
namespace Talmud.WitnessInertia
open Catalog

def test (v : Person) (initial : Prop) (changes : Nat) := v=«abaye» ∧ ((changes<2 ∧ initial) ∨ (2≤changes ∧ ¬initial))

theorem retain (n : Nat) :
    (∀ i : Prop, test «abaye» i n ↔ i) ↔ n<2 := by
  constructor
  · intro h; have k:=h True; simpa [test] using k
  · intro h i; simp [test,h,Nat.not_le.mpr h]

theorem opposition (n : Nat) :
    test «abaye» True n ↔ ¬test «abaye» False n := by
  simp [test] at * <;> omega

end Talmud.WitnessInertia
