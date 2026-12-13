import VerifiedTalmud.Catalog

namespace Talmud.GenealogyCounts
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:8.
MODELING: Represent only the three quoted counts of classes, leaving the resolution of the uncertain status cases to the text. Intermediate refers to the joint count of Gamliel and Eliezer. -/

def classes (p : Person) (base : Nat) (intermediate : Nat) (full : Nat) := p=«rabban-gamliel» ∧ base=8 ∧ intermediate=9 ∧ full=10

theorem middleCount (base : Nat) (intermediate : Nat) (full : Nat) : classes «rabban-gamliel» base intermediate full → 2*intermediate=base+full ∧ base<intermediate ∧ intermediate<full := by
  unfold classes at *
  grind

theorem uniqueAdjustment (base : Nat) (intermediate full step : Nat) : classes «rabban-gamliel» base intermediate full → (base+step=intermediate ∧ intermediate+step=full ↔ step=1) := by
  unfold classes at *
  grind

end Talmud.GenealogyCounts
