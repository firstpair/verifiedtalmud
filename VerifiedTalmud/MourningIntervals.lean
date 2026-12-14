import VerifiedTalmud.Catalog

namespace Talmud.MourningIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:7:15.
MODELING: Model only the first week and the subsequent period through day thirty in Yohanan's metaphor. Count days from one without converting the twelve months. -/

def initial (p : Person) (day : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 1≤day ∧ day≤7

def second (p : Person) (day : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 7<day ∧ day≤30

theorem coverage (day : Nat) : (initial «rabbi-yochanan-b-napacha» day ∨ second «rabbi-yochanan-b-napacha» day ↔ 1≤day ∧ day≤30) ∧ ¬(initial «rabbi-yochanan-b-napacha» day ∧ second «rabbi-yochanan-b-napacha» day) := by
  unfold initial second at *
  grind

theorem remainingSpan (day : Nat) : initial «rabbi-yochanan-b-napacha» day → ¬initial «rabbi-yochanan-b-napacha» (day+1) → ∀ n : Nat, (second «rabbi-yochanan-b-napacha» (day+n) ↔ 1≤n ∧ n≤23) := by
  unfold initial second at *
  grind

end Talmud.MourningIntervals
