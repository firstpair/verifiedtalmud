import VerifiedTalmud.Catalog

namespace Talmud.SynagogueDoors
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:1:13.
MODELING: Hisda’s plural doors, counted successively as a two-threshold test. No physical distance conversion assumed. -/

def entered (p : Person) (passed : Nat) := p=«rav-chisda» ∧ 2≤passed

theorem singularContrast (passed : Nat) : 1≤passed ∧ ¬entered «rav-chisda» passed ↔ passed=1 := by
  unfold entered at *
  grind

theorem remainingCrossings (passed : Nat) (extra : Nat) : entered «rav-chisda» (passed+extra) ↔ 2-passed≤extra := by
  unfold entered at *
  grind

end Talmud.SynagogueDoors
