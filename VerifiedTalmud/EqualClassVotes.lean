import VerifiedTalmud.Catalog

namespace Talmud.EqualClassVotes
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:6:2.
MODELING: Nehemiah’s majority is restricted here to opposing groups of women. The text excludes generalizing it to mixed classes. -/

def equalClassVotes (p : Person) (support : Nat) (deny : Nat) := p=«rabbi-nehemiyah» ∧ (deny<support)

theorem criterion (support : Nat) (deny : Nat) (h : equalClassVotes «rabbi-nehemiyah» support deny) : ¬equalClassVotes «rabbi-nehemiyah» (support-1) (deny+1) ↔ support≤deny+2 := by
  unfold equalClassVotes at *
  grind

theorem consequence (support : Nat) (deny : Nat) (k : Nat) : equalClassVotes «rabbi-nehemiyah» (support+k) (deny+k) ↔ equalClassVotes «rabbi-nehemiyah» support deny := by
  unfold equalClassVotes at *
  grind

end Talmud.EqualClassVotes
