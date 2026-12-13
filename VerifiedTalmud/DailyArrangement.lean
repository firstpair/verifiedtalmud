import VerifiedTalmud.Catalog

namespace Talmud.DailyArrangement
open Catalog

/- SOURCE: Yoma 46a:6–9.
MODELING: Rava cites every day against a proposed weekday restriction. Contrast Huna’s division between beginning and completion for the Sabbath override. Model only otherwise eligible parts of daily service. -/

def allowed (p : Person) (sabbath initial : Prop) := p=rava ∨ (p=«rav-huna» ∧ (¬sabbath ∨ initial))

theorem gap (s i : Prop) : allowed rava s i ∧ ¬allowed «rav-huna» s i ↔ s ∧ ¬i := by
  have h : «rav-huna» ≠ rava := by decide
  simp [allowed,h]

theorem change (i : Prop) : (allowed «rav-huna» True i ↔ allowed «rav-huna» False i) ↔ i := by
  have h : «rav-huna» ≠ rava := by decide
  simp [allowed,h]

end Talmud.DailyArrangement
