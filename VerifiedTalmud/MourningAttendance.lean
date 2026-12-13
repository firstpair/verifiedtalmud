import VerifiedTalmud.Catalog

namespace Talmud.MourningAttendance
open Catalog

/- SOURCE: Shabbat 152b:1.
MODELING: Count ten accompanying people on each of the seven days of Rav Yehuda’s visit, excluding Rav Yehuda. The report leaves attendance overlap open. -/

def account (p : Person) (distinctCount repeats : Nat) :=
 p=«rav-yehudah-b-yechezkel» ∧ distinctCount≥10 ∧ distinctCount+repeats=7*10

theorem bounds (d r : Nat) (h : account «rav-yehudah-b-yechezkel» d r) : d≤70 ∧ r≤60 := by
  unfold account at *
  grind

theorem models : account «rav-yehudah-b-yechezkel» 10 60 ∧ account «rav-yehudah-b-yechezkel» 70 0 := by
  unfold account at *
  grind

end Talmud.MourningAttendance
