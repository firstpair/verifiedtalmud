import VerifiedTalmud.Catalog

namespace Talmud.WashableQuarter
open Catalog

/- SOURCE: Niddah 62b:10–11.
MODELING: Use the garment example in Yohanan’s objection. Track the amount recovered by washing against the quarter-log threshold in common units. -/

def washableQuarter (p : Person) (initial : Nat) (held : Nat) (quarter : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (quarter≤initial-held)

theorem criterion (initial : Nat) (held : Nat) (quarter : Nat) (p : 0<quarter) : washableQuarter «rabbi-yochanan-b-napacha» initial held quarter ↔ held+quarter≤initial := by
  unfold washableQuarter at *
  grind

theorem consequence (initial : Nat) (held : Nat) (quarter : Nat) (h : washableQuarter «rabbi-yochanan-b-napacha» initial held quarter) (p : 0<quarter) : ¬washableQuarter «rabbi-yochanan-b-napacha» initial (held+1) quarter ↔ initial-held=quarter := by
  unfold washableQuarter at *
  grind

end Talmud.WashableQuarter
