import VerifiedTalmud.Catalog
/-! 5:5:4. OBJECTION Compare the three-vote example with Ila’s four-vote requirement in the enlarged court. -/
namespace Talmud.EnlargedCourtVotes
open Catalog

def votes (p : Option Person) (old added : Nat) := (if p = some «rabbi-ila-jerusalem» then 4 else 3) ≤ old+added

theorem disputed (x y : Nat) :
    (votes none x y ∧ ¬ votes (some «rabbi-ila-jerusalem») x y) ↔ x+y = 3 := by
  simp [votes]; omega

theorem twoOriginal (y : Nat) : votes (some «rabbi-ila-jerusalem») 2 y ↔ 2 ≤ y := by
  simp [votes]; omega

end Talmud.EnlargedCourtVotes
