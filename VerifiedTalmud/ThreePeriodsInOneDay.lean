import VerifiedTalmud.Catalog

namespace Talmud.ThreePeriodsInOneDay
open Catalog

/- SOURCE: Niddah 4b:13.
MODELING: Rav Pappa's example spans two partial daytime periods around a complete night. For this elapsed-time model use positive integral hours, allowing variable night length. Uniform lookback is twenty-four hours. -/

def exampleCase (p : Person) (firstPart : Nat) (middle : Nat) (lastPart : Nat) := p=«rav-pappa» ∧ firstPart>0 ∧ middle>0 ∧ lastPart>0 ∧ firstPart+middle+lastPart=24

theorem threePeriodsWithoutExtraTime (firstPart : Nat) (middle : Nat) (lastPart : Nat) : exampleCase «rav-pappa» firstPart middle lastPart → firstPart+middle<24 ∧ middle+lastPart<24 ∧ middle≤22 := by
  unfold exampleCase at *
  grind

theorem variableSplit (firstPart : Nat) (middle : Nat) (lastPart : Nat) : exampleCase «rav-pappa» firstPart middle lastPart → (exampleCase «rav-pappa» (firstPart-1) middle (lastPart+1) ↔ 1<firstPart) := by
  unfold exampleCase at *
  grind

end Talmud.ThreePeriodsInOneDay
