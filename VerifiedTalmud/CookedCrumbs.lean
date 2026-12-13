import VerifiedTalmud.Catalog

namespace Talmud.CookedCrumbs
open Catalog

/- SOURCE: Berakhot 37b:5–6.
MODELING: Size is the largest piece in a common unit. Bread indicates the opening bread blessing. Closing counts either the three separate blessings or the single abridgment in Rav Yosef’s rule. -/

def pairing (p : Person) (size : Nat) (olive : Nat) (closing : Nat) (bread : Prop) := p=«rav-yosef-b-chiyya» ∧ (bread ↔ size≥olive) ∧ (bread → closing=3) ∧ (¬bread → closing=1)

theorem reverseInference (size : Nat) (olive : Nat) (closing : Nat) (bread : Prop) : pairing «rav-yosef-b-chiyya» size olive closing bread → (closing=3 ↔ size≥olive) ∧ (closing=1 ↔ size<olive) := by
  unfold pairing at *
  grind

theorem splittingAPiece (olive : Nat) (n m : Nat) (first second : Prop) : olive>0 → pairing «rav-yosef-b-chiyya» olive olive n first → pairing «rav-yosef-b-chiyya» (olive-1) olive m second → first ∧ ¬second ∧ n=m+2 := by
  unfold pairing at *
  grind

end Talmud.CookedCrumbs
