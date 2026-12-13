import VerifiedTalmud.Catalog

namespace Talmud.EightLogs
open Catalog

/- SOURCE: Sukkah 48b:2.
MODELING: Model Judah’s one log on each of the eight festival days. Track aggregate quantities only and assume whole logs. -/

def schedule (p : Person) (days used : Nat) := p=«rabbi-yehudah-b-ilai» ∧ days≤8 ∧ used=days

theorem finish (d a b : Nat) (h : schedule «rabbi-yehudah-b-ilai» d a) : schedule «rabbi-yehudah-b-ilai» 8 (a+b) ↔ b=8-d := by
  unfold schedule at *
  grind

theorem join (d e x y : Nat) (h : schedule «rabbi-yehudah-b-ilai» d x) (k : schedule «rabbi-yehudah-b-ilai» e y) : schedule «rabbi-yehudah-b-ilai» 8 (x+y) ↔ d+e=8 := by
  unfold schedule at *
  grind

end Talmud.EightLogs
