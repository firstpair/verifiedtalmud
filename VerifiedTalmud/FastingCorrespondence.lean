import VerifiedTalmud.Catalog

namespace Talmud.FastingCorrespondence
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:2:10.
MODELING: Helbo and Samuel bar Nahman’s twenty-four occurrences interpreted as separate tokens across three terms. No equal frequencies assumed. -/

def total (p : Person) (song : Nat) (prayer : Nat) (plea : Nat) := p=«rabbi-helbo» ∧ song+prayer+plea=24

theorem frequencyBound (song : Nat) (prayer : Nat) (plea : Nat) : total «rabbi-helbo» song prayer plea → 8≤song ∨ 8≤prayer ∨ 8≤plea := by
  unfold total at *
  grind

theorem balancedLimit (song : Nat) (prayer : Nat) (plea : Nat) : total «rabbi-helbo» song prayer plea → song≤8 → prayer≤8 → plea≤8 → song=8 ∧ prayer=8 ∧ plea=8 := by
  unfold total at *
  grind

end Talmud.FastingCorrespondence
