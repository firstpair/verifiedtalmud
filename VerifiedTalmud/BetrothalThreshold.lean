import VerifiedTalmud.Catalog

namespace Talmud.BetrothalThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:7:3.
MODELING: Compare Eleazar’s correction to betrothal with waiting for marriage in an otherwise eligible case. Use ordered legal instants. -/

def corrected (p : Person) (betrothal : Nat) (time : Nat) := p=«rabbi-elazar-b-pedat» ∧ betrothal≤time

def literal (marriage : Nat) (time : Nat) := marriage≤time

theorem interveningInterval (betrothal : Nat) (marriage : Nat) (time : Nat) : corrected «rabbi-elazar-b-pedat» betrothal time ∧ ¬literal marriage time ↔ betrothal≤time ∧ time<marriage := by
  unfold corrected literal at *
  grind

theorem firstDistinction (betrothal : Nat) (marriage : Nat) : corrected «rabbi-elazar-b-pedat» betrothal betrothal ∧ ¬literal marriage betrothal ↔ betrothal<marriage := by
  unfold corrected literal at *
  grind

end Talmud.BetrothalThreshold
