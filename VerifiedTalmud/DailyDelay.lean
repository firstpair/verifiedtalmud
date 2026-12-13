import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 6b:3. Rava's daily repetition and his reading of the baraita at 6b:5.
MODEL: Count whole days during which an outstanding obligation remains after the third festival. Separate onset from multiplicity.
-/
namespace Talmud.DailyDelay
open Catalog

def violations (v : Person) (daily : Bool) (days : Nat) :=
  if v = «rava» ∧ daily then days else min days 1

theorem onset (d : Nat) :
    0 < violations «rava» true d ↔ 0 < violations «rava» false d := by
  simp [violations]; omega

theorem excess (d : Nat) :
    violations «rava» true d - violations «rava» false d = d-1 := by
  simp [violations]; omega

theorem notAdditive (a b : Nat) :
    violations «rava» false (a+b) <
      violations «rava» false a + violations «rava» false b ↔ 0 < a ∧ 0 < b := by
  simp [violations]; omega

end Talmud.DailyDelay
