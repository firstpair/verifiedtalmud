import VerifiedTalmud.Catalog

namespace Talmud.CalendarTestimony
open Catalog

/- SOURCE: Pesachim 11b:10–11.
MODELING: Model two possible reports for a single date just after a month extended by one day. A witness missing the extension numbers the day one too high. No additional allowance for error is assumed. -/

def compatible (actual : Nat) (first : Nat) (second : Nat) := (first=actual ∨ first=actual+1) ∧ (second=actual ∨ second=actual+1)

theorem recoveringTheDate (actual : Nat) (first : Nat) (second : Nat) : compatible actual first second → first<second → actual=first ∧ second=first+1 := by
  unfold compatible at *
  grind

theorem commonDateCriterion (first : Nat) (second : Nat) : (∃ d, compatible d first second) ↔ first≤second+1 ∧ second≤first+1 := by
  unfold compatible
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨min first second, by omega⟩

end Talmud.CalendarTestimony
