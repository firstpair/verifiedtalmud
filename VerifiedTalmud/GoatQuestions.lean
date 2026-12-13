import VerifiedTalmud.Catalog
/-! 101a:8–10. DIALOGUE Nehemiah’s account of Moses and Aaron. Test only the three proposed disqualifications, leaving the later disagreement about eating separate. -/
namespace Talmud.GoatQuestions
open Catalog

inductive Issue where | broughtIn | takenOut | offeredBySons deriving DecidableEq
def openIssue (speaker hearer : Person) (i : Issue) (answered : Nat) :=
  speaker = «moses» ∧ hearer = «aaron» ∧
    answered < (match i with | .broughtIn => 1 | .takenOut => 2 | .offeredBySons => 3)

theorem remaining (i : Issue) : openIssue «moses» «aaron» i 2 ↔ i = .offeredBySons := by
  cases i <;> unfold openIssue <;> decide

theorem finished (n : Nat) :
    (∀ i, ¬openIssue «moses» «aaron» i n) ↔ n ≥ 3 := by
  constructor
  · intro h; simpa [openIssue] using h .offeredBySons
  · intro h i; cases i <;> simp [openIssue] <;> omega

end Talmud.GoatQuestions
