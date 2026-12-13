import VerifiedTalmud.Catalog

namespace Talmud.FourReadingsIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:5:2.
MODELING: Number successive reading opportunities. Model the two proposed uninterrupted pairs as consecutive positions, with Purim denoting its relevant reading opportunity. Test conjunction without claiming agreement. -/

def first (p : Person) (purim : Nat) (cow : Nat) := p=«rav-chiya-b-ashi» ∧ cow=purim+1

def next (p : Person) (cow : Nat) (month : Nat) := p=«rabbi-levi» ∧ month=cow+1

theorem jointSpacing (purim : Nat) (cow : Nat) (month : Nat) : first «rav-chiya-b-ashi» purim cow → next «rabbi-levi» cow month → month=purim+2 ∧ 2*cow=month+purim := by
  unfold first next at *
  grind

theorem locatingAnInterruption (purim : Nat) (cow : Nat) (month : Nat) : first «rav-chiya-b-ashi» purim cow → cow<month → (¬next «rabbi-levi» cow month ↔ purim+2<month) := by
  unfold first next at *
  grind

end Talmud.FourReadingsIntervals
