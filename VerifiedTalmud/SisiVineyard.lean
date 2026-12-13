import VerifiedTalmud.Catalog

namespace Talmud.SisiVineyard
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:8:8.
MODELING: Samuel’s father compares Levi bar Sisi with the last vine. Use average initial output, not equal yield of individual vines. -/

def exampleRule (p : Person) (vines : Nat) (barrels : Nat) (lastVine : Nat) := p=«levi-b-sisi» ∧ vines=100 ∧ barrels=100 ∧ lastVine=barrels

theorem concentration (vines : Nat) (barrels : Nat) (lastVine : Nat) : exampleRule «levi-b-sisi» vines barrels lastVine → barrels=vines ∧ lastVine=100 := by
  unfold exampleRule at *
  grind

theorem earlierEqualYieldImpossible (vines : Nat) (barrels : Nat) (lastVine : Nat) (others : Nat) : exampleRule «levi-b-sisi» vines barrels lastVine → barrels=lastVine+others → others=0 := by
  unfold exampleRule at *
  grind

end Talmud.SisiVineyard
