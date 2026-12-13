import VerifiedTalmud.Catalog
/-! 46a:4–5. DISPUTE Count blessings for repeated donning in one day according to the two announced rulings. Practice is reported separately. -/
namespace Talmud.BlessingPractice
open Catalog

def stated (p : Person) (n : Nat) := if p = «abaye» then n else min n 1

theorem difference (n : Nat) : stated «abaye» n ≠ stated «rava» n ↔ n ≥ 2 := by
  have e : «rava» ≠ «abaye» := by decide
  simp [stated,e]; omega

theorem repeats (n : Nat) :
    stated «abaye» (n+1) = stated «rava» (n+1) + n := by
  have e : «rava» ≠ «abaye» := by decide
  simp [stated,e]; omega

end Talmud.BlessingPractice
