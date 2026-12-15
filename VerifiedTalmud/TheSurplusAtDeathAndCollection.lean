import VerifiedTalmud.Catalog
/-! 91a:19. Use whole dinars and truncated subtraction. The loss of the numerical margin leaves the heirs’ prior acquisition intact in the stated case. True denotes a surplus at the indicated time. Preserve the closing question as undecided here. -/
namespace Talmud.TheSurplusAtDeathAndCollection
open Catalog

def words : List String := ["פשיטא", "מרובין", "ונתמעטו", "כבר", "זכו", "בהן", "יורשין", "מועטין", "ונתרבו", "מאי"]

abbrev surplus (estate claims : Nat) := claims + 1 ≤ estate
abbrev outcome (early late : Bool) : Option Bool := if early && !late then some true else none

theorem textualCase (claims loss : Nat) :
    ((words.drop 0).take 7 = ["פשיטא", "מרובין", "ונתמעטו", "כבר", "זכו", "בהן", "יורשין"]) ∧
    (¬ surplus (claims + 1 - loss) claims ↔ 0 < loss) := by
  refine ⟨by decide, ?_⟩
  unfold surplus; omega

theorem consequence  :
    ((words.drop 3).take 4 = ["כבר", "זכו", "בהן", "יורשין"] ∧
     (words.drop 7).take 3 = ["מועטין", "ונתרבו", "מאי"]) ∧
    (outcome true false = some true ∧ outcome false true = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSurplusAtDeathAndCollection
