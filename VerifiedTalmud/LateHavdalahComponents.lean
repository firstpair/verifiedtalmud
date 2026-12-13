import VerifiedTalmud.Catalog

namespace Talmud.LateHavdalahComponents
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:2:14.
MODELING: Use day zero for the immediate opportunity and four successive increments through Thursday. Restrict the comparison to this stated window. Zeira is among the transmitters, and the bracketed intermediate link is left open. -/

def distinction (p : Person) (delay : Nat) := p=«rav-zera» ∧ delay≤4

def fire (delay : Nat) := delay=0

theorem separatedBlessings (delay : Nat) : distinction «rav-zera» delay ∧ ¬fire delay ↔ 1≤delay ∧ delay≤4 := by
  unfold distinction fire at *
  grind

theorem oneDayLater (delay : Nat) : distinction «rav-zera» (delay+1) ∧ ¬fire (delay+1) ↔ delay<4 := by
  unfold distinction fire at *
  grind

end Talmud.LateHavdalahComponents
