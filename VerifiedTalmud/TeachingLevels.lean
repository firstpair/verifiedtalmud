import VerifiedTalmud.Catalog

namespace Talmud.TeachingLevels
open Catalog

/- SOURCE: Taanit 26b:13–15.
MODELING: For the formulations about Meir use nested levels of endorsement. Public teaching includes private advice, and both imply tolerance of an existing practice. Keep the later ruling for Yose separate. -/

def endorses (p : Person) (level : Nat) :=
  level ≤ (if p=rav then 2 else if p=rava then 1 else 0)

theorem advice (n : Nat) : (endorses rav n ∧ endorses rava n ∧ ¬endorses «rabbi-yochanan-b-napacha» n) ↔ n=1 := by
  have x : rava ≠ rav := by decide
  have y : «rabbi-yochanan-b-napacha» ≠ rav := by decide
  have z : «rabbi-yochanan-b-napacha» ≠ rava := by decide
  simp [endorses,x,y,z]; omega

theorem teach (n : Nat) : (endorses rav n ∧ ¬endorses rava n) ↔ n=2 := by
  have h : rava ≠ rav := by decide
  simp [endorses,h]; omega

end Talmud.TeachingLevels
