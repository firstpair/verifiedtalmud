import VerifiedTalmud.Catalog

namespace Talmud.BetrothalChain
open Catalog

/- SOURCE: Nedarim 71a:4.
MODELING: The baraita supporting Shmuel allows repeated same-day betrothals after a fiancé dies without hearing the vow. Use ordered day numbers for first, any intermediate and last, leaving other conditions fixed. -/

def betrothalChain (p : Person) (start : Nat) (middle : Nat) (last : Nat) := p=«shmuel-(amora)» ∧ (start≤middle ∧ middle≤last ∧ start=last)

theorem criterion (start : Nat) (middle : Nat) (last : Nat) : betrothalChain «shmuel-(amora)» start middle last ↔ start=middle ∧ middle=last := by
  unfold betrothalChain at *
  grind

theorem consequence (start : Nat) (middle : Nat) (last : Nat) (nextDay : Nat) (h : betrothalChain «shmuel-(amora)» start middle last) (j : betrothalChain «shmuel-(amora)» middle last nextDay) : betrothalChain «shmuel-(amora)» start middle nextDay := by
  unfold betrothalChain at *
  grind

end Talmud.BetrothalChain
