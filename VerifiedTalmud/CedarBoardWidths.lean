import VerifiedTalmud.Catalog

namespace Talmud.CedarBoardWidths
open Catalog

/- SOURCE: Sukkah 14b:8.
MODELING: Use the cedar-board report supporting Rav in ticks per handbreadth. No other roofing issue is present. -/

def meir (p : Person) (width : Nat) (unit : Nat) := p=«rabbi-meir» ∧ width<4*unit

def judah (p : Person) (width : Nat) (unit : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (width<4*unit ∨ 4*unit≤width)

theorem exactBoundary (width : Nat) (unit : Nat) : judah «rabbi-yehudah-b-ilai» width unit ∧ ¬meir «rabbi-meir» width unit ↔ 4*unit≤width := by
  unfold meir judah at *
  grind

theorem oneUnitReduction (width : Nat) (unit : Nat) : 0<unit → ¬meir «rabbi-meir» width unit → (meir «rabbi-meir» (width-1) unit ↔ width=4*unit) := by
  unfold meir at *
  grind

end Talmud.CedarBoardWidths
