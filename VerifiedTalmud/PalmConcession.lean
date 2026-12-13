import VerifiedTalmud.Catalog

namespace Talmud.PalmConcession
open Catalog

/- SOURCE: Bava Batra 33a:4–5.
MODELING: Ḥisda limits title established by admission to the period starting with that admission. Compare the prior produce claim, without supplying the continuation of Abaye and Rava’s dissent. -/

def palmConcession (p : Person) (start : Nat) (admission : Nat) (fruit : Nat) := p=«rav-chisda» ∧ (start≤fruit ∧ fruit<admission)

theorem criterion (start : Nat) (admission : Nat) (fruit : Nat) (h : palmConcession «rav-chisda» start admission fruit) : start<admission := by
  unfold palmConcession at *
  grind

theorem consequence (start : Nat) (admission : Nat) : palmConcession «rav-chisda» start admission (admission-1) ↔ start<admission := by
  unfold palmConcession at *
  grind

end Talmud.PalmConcession
