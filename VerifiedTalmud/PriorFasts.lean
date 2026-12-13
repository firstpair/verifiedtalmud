import VerifiedTalmud.Catalog

namespace Talmud.PriorFasts
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:14:1–2.
MODELING: Apply the rival definitions of beginning a fast series to Gamliel's continuation rule. Meir distinguishes not interrupting from completing. Nothing here licenses a new series. -/

def once (p : Person) (previous : Nat) := p=«rabban-gamliel» ∧ 1≤previous

def twice (p : Person) (previous : Nat) := p=«rabban-gamliel» ∧ 2≤previous

theorem uniqueDisputedHistory (previous : Nat) : ¬(once «rabban-gamliel» previous ↔ twice «rabban-gamliel» previous) ↔ previous=1 := by
  unfold once twice at *
  grind

theorem oneFurtherFast (previous : Nat) : twice «rabban-gamliel» (previous+1) ↔ once «rabban-gamliel» previous := by
  unfold once twice at *
  grind

end Talmud.PriorFasts
