import VerifiedTalmud.Catalog

namespace Talmud.DistantReport
open Catalog

/- SOURCE: Pesachim 4a:1–2.
MODELING: Hiyya’s conduct supports counting part of the day for a distant report. Count discrete elapsed units, including any positive part. Compare with waiting for a full day of arbitrary positive length. -/

def sufficient (p : Person) (start : Nat) (stop : Nat) := p=«rabbi-chiyya» ∧ (start<stop)

theorem criterion (start : Nat) (stop : Nat) (day : Nat) : sufficient «rabbi-chiyya» start stop ∧ ¬(start+day≤stop) ↔ 0<stop-start ∧ stop-start<day := by
  unfold sufficient at *
  grind

theorem consequence (start : Nat) (stop : Nat) : ¬sufficient «rabbi-chiyya» start stop ∧ sufficient «rabbi-chiyya» start (stop+1) ↔ start=stop := by
  unfold sufficient at *
  grind

end Talmud.DistantReport
