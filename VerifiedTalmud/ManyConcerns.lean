import VerifiedTalmud.Catalog

namespace Talmud.ManyConcerns
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:3:3.
MODELING: Model Haggai’s closing focus by distinguishing all worries from the one announced for the fast. Count distinct concerns. Leave the two-calamity alarm separate. -/

def focus (p : Person) (worries : Nat) (selected : Nat) (other : Nat) := p=«rabbi-haggai» ∧ selected=1 ∧ worries=selected+other

theorem residualConcerns (worries : Nat) (selected : Nat) (other : Nat) : focus «rabbi-haggai» worries selected other → 1<worries → 0<other ∧ other<worries := by
  unfold focus at *
  grind

theorem noJointAnnouncement (worries : Nat) (selected : Nat) (other : Nat) : focus «rabbi-haggai» worries selected other → (selected=worries ↔ other=0) := by
  unfold focus at *
  grind

end Talmud.ManyConcerns
