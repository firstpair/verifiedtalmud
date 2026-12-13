import VerifiedTalmud.Catalog

namespace Talmud.SinaiTwoCalendars
open Catalog

/- SOURCE: Yoma 4b:4.
MODELING: Separate ordinal day of the cloud interval from calendar date. Model Yose the Galilean's sixth-day giving and a seventh-day call using inclusive day numbering. -/

def dateRule (p : Person) (giving : Nat) := p=«rabbi-yose-hagelili» ∧ giving=6

def count (firstDay : Nat) (callDay : Nat) := callDay=firstDay+6 ∧ 1≤firstDay

theorem cannotBeInitialGiving (firstDay : Nat) (callDay : Nat) (giving : Nat) : dateRule «rabbi-yose-hagelili» giving → count firstDay callDay → giving<callDay := by
  unfold dateRule count at *
  grind

theorem laterInterval (firstDay : Nat) (callDay : Nat) (giving : Nat) : dateRule «rabbi-yose-hagelili» giving → count firstDay callDay → giving<firstDay → 13≤callDay := by
  unfold dateRule count at *
  grind

end Talmud.SinaiTwoCalendars
