import VerifiedTalmud.Catalog

namespace Talmud.OneBirdSign
open Catalog

/- SOURCE: Chullin 61a:1–4.
MODELING: Compare Hiyya’s one-sign argument with the proposed all-four test. Treat the signs as a count from zero to four and isolate the initial reasoning only. -/

def oneBirdSign (p : Person) (signs : Nat) := p=«rabbi-chiyya» ∧ (1≤signs ∧ signs<4)

theorem criterion (signs : Nat) : oneBirdSign «rabbi-chiyya» signs ↔ signs=1 ∨ signs=2 ∨ signs=3 := by
  unfold oneBirdSign at *
  grind

theorem consequence (signs : Nat) (h : oneBirdSign «rabbi-chiyya» signs) (k : Nat) : signs+k=4 ↔ k=4-signs := by
  unfold oneBirdSign at *
  grind

end Talmud.OneBirdSign
