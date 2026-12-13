import VerifiedTalmud.Catalog

namespace Talmud.FleeceMinima
open Catalog

/- SOURCE: Chullin 135a:4.
MODELING: Five fleeces in dinar weights. Four equal fleeces and a fifth tested against Dosa’s individual minimum. Interpret a maneh and a half as 150. -/

def liable (p : Person) (four last : Nat) := p=«rabbi-dosa-b-harkinas» ∧ 150≤four ∧ 150≤last

theorem equal (x y : Nat) (h : 4*x+y=750) : liable «rabbi-dosa-b-harkinas» x y ↔ x=y := by
  unfold liable at *
  grind

theorem counter (n : Nat) : 750≤4*(151+n)+149 ∧ ¬liable «rabbi-dosa-b-harkinas» (151+n) 149 := by
  unfold liable at *
  grind

end Talmud.FleeceMinima
