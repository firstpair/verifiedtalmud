import VerifiedTalmud.Catalog

namespace Talmud.LastJubileeRange
open Catalog

/- SOURCE: Sanhedrin 97b:2.
MODELING: Take Elijah's minimum and the last-cycle reading conditionally. Use fifty years per Jubilee as in the English, with elapsed years indexed from zero. No date or completed interval is predicted. -/

def possible (p : Person) (cycles : Nat) (offset : Nat) (year : Nat) := p=«elijah» ∧ 85≤cycles ∧ offset<50 ∧ year+50=50*cycles+offset

theorem earliestElapsedCount (cycles : Nat) (offset : Nat) (year : Nat) : possible «elijah» cycles offset year → 4200≤year ∧ year<50*cycles := by
  unfold possible at *
  grind

theorem uncertainEndpoint (cycles : Nat) (offset : Nat) (year : Nat) : possible «elijah» cycles offset year → year<4250 → cycles=85 ∧ possible «elijah» 85 0 4200 ∧ possible «elijah» 85 49 4249 := by
  unfold possible at *
  grind

end Talmud.LastJubileeRange
