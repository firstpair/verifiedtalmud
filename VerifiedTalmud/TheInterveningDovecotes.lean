import VerifiedTalmud.Catalog
/-! 83a:11. Classify the three suggested exceptions to the independent private-dovecote restriction in this baraita. The separate city rule remains open. Near means within the applicable range. Compare a protected third party with the final answer of common ownership. -/
namespace Talmud.TheInterveningDovecotes
open Catalog

def words : List String := ["ותיפוק", "ליה", "משום", "שובכין", "גופייהו", "איבעית", "אימא", "בדעובד", "כוכבים", "ואיבעית", "אימא", "בדהפקר", "ואיבעית", "אימא", "בדידיה:"]

inductive Owner where | otherIsraelite | gentile | noneHeld | trapper deriving DecidableEq
open Owner
abbrev independentBar (o : Owner) (near : Bool) := o = otherIsraelite ∧ near = true

theorem textualCase (o : Owner) :
    ((words.drop 2).take 3 = ["משום", "שובכין", "גופייהו"] ∧
     (words.drop 5).take 10 = ["איבעית", "אימא", "בדעובד", "כוכבים", "ואיבעית", "אימא", "בדהפקר", "ואיבעית", "אימא", "בדידיה:"]) ∧
    (¬ independentBar o true ↔ o ∈ [gentile,noneHeld,trapper]) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Bool) :
    ((words.drop 0).take 5 = ["ותיפוק", "ליה", "משום", "שובכין", "גופייהו"] ∧
     (words.drop 12).take 3 = ["ואיבעית", "אימא", "בדידיה:"]) ∧
    ((independentBar otherIsraelite n ∧ ¬ independentBar trapper n) ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheInterveningDovecotes
