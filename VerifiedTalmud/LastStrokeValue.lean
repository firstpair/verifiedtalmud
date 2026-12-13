import VerifiedTalmud.Catalog

namespace Talmud.LastStrokeValue
open Catalog

/- SOURCE: Avodah Zarah 19b:12–14.
MODELING: Elazar’s incremental wage account as explained by the last stroke. Use sub-peruta units without assuming equal value per act. -/

def lastOnly (p : Person) (last : Nat) (unit : Nat) := p=«rabbi-elazar-b-pedat» ∧ last<unit

def whole (earlier : Nat) (last : Nat) (unit : Nat) := unit≤earlier+last

theorem accumulationGap (earlier : Nat) (last : Nat) (unit : Nat) : lastOnly «rabbi-elazar-b-pedat» last unit → (whole earlier last unit ↔ unit-last≤earlier) := by
  unfold lastOnly whole at *
  grind

theorem necessaryPriorWork (earlier : Nat) (last : Nat) (unit : Nat) : lastOnly «rabbi-elazar-b-pedat» last unit → whole earlier last unit → earlier>0 := by
  unfold lastOnly whole at *
  grind

end Talmud.LastStrokeValue
