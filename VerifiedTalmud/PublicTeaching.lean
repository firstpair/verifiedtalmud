import VerifiedTalmud.Catalog

namespace Talmud.PublicTeaching
open Catalog

/- SOURCE: Zevachim 18a:6.
MODELING: Rav’s abstention from teaching publicly spans one festival point until the next. Model a half-open interval of discrete times, not a universal teaching rule. -/

def publicTeaching (p : Person) (start : Nat) (time : Nat) (nextDay : Nat) := p=rav ∧ (start≤time ∧ time<nextDay)

theorem criterion (start : Nat) (nextDay : Nat) : publicTeaching rav start start nextDay ↔ start<nextDay := by
  unfold publicTeaching at *
  grind

theorem consequence (start : Nat) (time : Nat) (nextDay : Nat) : publicTeaching rav start time nextDay ∧ ¬publicTeaching rav start (time+1) nextDay ↔ start≤time ∧ time+1=nextDay := by
  unfold publicTeaching at *
  grind

end Talmud.PublicTeaching
