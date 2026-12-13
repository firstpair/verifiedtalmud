import VerifiedTalmud.Catalog

namespace Talmud.WritingCourt
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:7:1.
MODELING: Leave Hananiah of Ono unlinked since the catalog spelling is Hanina. Compare the express two-person and three-person instructions. Interpret Yose’s objection even for the great court as rejecting delegation for these instructions. Model the ten-person signature example separately, with an available writer and otherwise eligible signers. -/

def delegate (p : Person) (n : Nat) (explicitWrite : Prop) :=
  p = «rabbi-meir» ∧ n = 3 ∧ ¬explicitWrite

theorem reported (n : Nat) (w : Prop) :
    (delegate «rabbi-meir» n w ∧
      ¬delegate «rabbi-yose-b-chalafta» n w) ↔ n = 3 ∧ ¬w := by
  have a : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  simp [delegate,a]

theorem wording (n : Nat) :
    (delegate «rabbi-meir» n False ∧ ¬delegate «rabbi-meir» n True) ↔ n = 3 := by
  simp [delegate]

def enough (allSign : Bool) (missing : Nat) :=
  (if allSign then 10 else 2) ≤ 10 - missing

theorem losses (m : Nat) :
    (enough false m ∧ ¬enough true m) ↔ 1 ≤ m ∧ m ≤ 8 := by
  simp [enough]
  <;> omega

end Talmud.WritingCourt
