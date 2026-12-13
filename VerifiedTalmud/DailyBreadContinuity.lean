import VerifiedTalmud.Catalog

namespace Talmud.DailyBreadContinuity
open Catalog

/- SOURCE: Megillah 21a:5–6.
MODELING: Read Yose's permission as explained by the English, requiring no whole empty day. Assume a within-day interval without bread and bread present outside it. Compare with continuous presence. -/

def daily (p : Person) (removed : Nat) (replaced : Nat) (dayEnd : Nat) := p=«rabbi-yose-b-chalafta» ∧ replaced-removed<dayEnd

def unbroken (removed : Nat) (replaced : Nat) := replaced=removed

theorem permittedInterruption (removed : Nat) (replaced : Nat) (dayEnd : Nat) : removed≤replaced → replaced≤dayEnd → (daily «rabbi-yose-b-chalafta» removed replaced dayEnd ∧ ¬unbroken removed replaced ↔ removed<replaced ∧ (0<removed ∨ replaced<dayEnd)) := by
  unfold daily unbroken at *
  grind

theorem remainingCoverage (removed : Nat) (replaced : Nat) (dayEnd : Nat) : removed≤replaced → replaced≤dayEnd → (daily «rabbi-yose-b-chalafta» removed replaced dayEnd ↔ 0<removed ∨ replaced<dayEnd) := by
  unfold daily at *
  grind

end Talmud.DailyBreadContinuity
