import VerifiedTalmud.Catalog

namespace Talmud.OlivePressStages
open Catalog

/- SOURCE: Moed Katan 11b:1–2.
MODELING: Model progress for turned olives after the listed interruption, coding no further work as zero, the first pressing as one and full completion as two. -/

def judah (p : Person) (stage : Nat) := p=«rabbi-yehudah-b-ilai» ∧ stage≤1

def yose (p : Person) (stage : Nat) := p=«rabbi-yose-b-chalafta» ∧ stage≤2

theorem differenceInPermission (stage : Nat) : ¬(judah «rabbi-yehudah-b-ilai» stage ↔ yose «rabbi-yose-b-chalafta» stage) ↔ stage=2 := by
  unfold judah yose at *
  grind

theorem oneMoreStage (stage : Nat) : judah «rabbi-yehudah-b-ilai» stage ∧ ¬judah «rabbi-yehudah-b-ilai» (stage+1) ∧ yose «rabbi-yose-b-chalafta» (stage+1) ↔ stage=1 := by
  unfold judah yose at *
  grind

end Talmud.OlivePressStages
