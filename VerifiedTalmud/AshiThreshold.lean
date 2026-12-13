import VerifiedTalmud.Catalog

namespace Talmud.AshiThreshold
open Catalog

/- SOURCE: Shabbat 107b:11.
MODELING: Ashi interprets Shmuel’s drying criterion to include the earlier surface sign. Compare common area units in the region between the fins, distinguishing dry from additional qualifying area. -/

def ashiThreshold (p : Person) (dry : Nat) (extra : Nat) (unit : Nat) := p=«rav-ashi» ∧ (unit≤dry+extra)

theorem criterion (dry : Nat) (extra : Nat) (unit : Nat) : ashiThreshold «rav-ashi» dry extra unit ↔ unit-dry≤extra := by
  unfold ashiThreshold at *
  grind

theorem consequence (dry : Nat) (unit : Nat) : ashiThreshold «rav-ashi» dry 1 unit ∧ ¬ashiThreshold «rav-ashi» dry 0 unit ↔ dry+1=unit := by
  unfold ashiThreshold at *
  grind

end Talmud.AshiThreshold
