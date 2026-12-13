import VerifiedTalmud.Catalog

namespace Talmud.DailyJudgment
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 1:3:2.
MODELING: For Isaac’s report in Rabbi’s name take one daily review each for king and public. Compare a hypothetical count applying Yose’s every-moment frequency to one individual. Time slots are abstract. -/

def daily (p : Person) (days : Nat) (judgments : Nat) := p=«isaac-rabba» ∧ judgments=2*days

theorem equalFrequencies (days : Nat) (judgments : Nat) : daily «isaac-rabba» days judgments → judgments=days+days := by
  unfold daily at *
  grind

theorem frequencyContrast (days : Nat) (judgments : Nat) : daily «isaac-rabba» days judgments → (judgments<3*days ↔ days>0) := by
  unfold daily at *
  grind

end Talmud.DailyJudgment
