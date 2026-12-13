import VerifiedTalmud.Catalog

namespace Talmud.TribalJudge
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:3:1–2.
MODELING: Mattaniah construes the tribal case as the chief. Count seated judges with vacancies or additions as a planning example for this single case. Use the exact prescribed size. -/

def panel (p : Person) (regular : Nat) (extra : Nat) := p=«rebbi-mattaniah» ∧ (regular+extra=71)

theorem criterion (regular : Nat) (extra : Nat) (h : regular≤71) : panel «rebbi-mattaniah» regular extra ↔ extra=71-regular := by
  unfold panel at *
  grind

theorem consequence (regular : Nat) (extra : Nat) (h : panel «rebbi-mattaniah» regular extra) : regular≠extra := by
  unfold panel at *
  grind

end Talmud.TribalJudge
