import VerifiedTalmud.Catalog

namespace Talmud.HourOfBurning
open Catalog

/- SOURCE: Pesachim 15b:7–9.
MODELING: Yohanan restricts the dispute about joint burning to the sixth hour. Test only hours six and seven using ticks from the beginning of the day. Hour six starts after five complete hours. -/

def disputed (p : Person) (tick : Nat) (u : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (5*u≤tick ∧ tick<6*u)

theorem criterion (tick : Nat) (u : Nat) (h : 0<u) : disputed «rabbi-yochanan-b-napacha» tick u ∧ ¬disputed «rabbi-yochanan-b-napacha» (tick+1) u ↔ tick+1=6*u := by
  unfold disputed at *
  grind

theorem consequence (tick : Nat) (u : Nat) : disputed «rabbi-yochanan-b-napacha» (tick*2) (u*2) ↔ disputed «rabbi-yochanan-b-napacha» tick u := by
  unfold disputed at *
  grind

end Talmud.HourOfBurning
