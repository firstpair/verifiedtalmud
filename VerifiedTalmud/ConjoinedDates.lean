import VerifiedTalmud.Catalog

namespace Talmud.ConjoinedDates
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:1:9.
MODELING: Illustrate Judah’s conjunctive language versus Meir’s alternatives with a common value threshold. Do not infer consent from value alone. -/

def together (p : Person) (one : Nat) (two : Nat) (three : Nat) (unit : Nat) := p=«rabbi-yehudah-b-ilai» ∧ unit≤one+two+three

def individual (p : Person) (one : Nat) (two : Nat) (three : Nat) (unit : Nat) := p=«rabbi-meir» ∧ (unit≤one ∨ unit≤two ∨ unit≤three)

theorem alternativeImpliesTotal (one : Nat) (two : Nat) (three : Nat) (unit : Nat) : individual «rabbi-meir» one two three unit → together «rabbi-yehudah-b-ilai» one two three unit := by
  unfold together individual at *
  grind

theorem combinedOnly  : together «rabbi-yehudah-b-ilai» 1 1 1 2 ∧ ¬individual «rabbi-meir» 1 1 1 2 := by
  unfold together individual at *
  grind

end Talmud.ConjoinedDates
