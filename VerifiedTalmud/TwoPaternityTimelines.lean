import VerifiedTalmud.Catalog

namespace Talmud.TwoPaternityTimelines
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:2:1.
MODELING: Represent the two candidate chronologies by idealized nine and seven month counts from the first and second reference points. This is a formal consistency test of the textual alternatives only. -/

def first (birth : Nat) := birth=9

def later (gap : Nat) (birth : Nat) := birth=gap+7

theorem uniqueAmbiguity (gap : Nat) (birth : Nat) : first birth ∧ later gap birth ↔ gap=2 ∧ birth=9 := by
  unfold first later at *
  grind

theorem orderingOutsideTheTie (gap : Nat) (birth : Nat) : later gap birth → (9<birth ↔ 2<gap) ∧ (birth<9 ↔ gap<2) := by
  unfold later at *
  grind

end Talmud.TwoPaternityTimelines
