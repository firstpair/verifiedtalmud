import VerifiedTalmud.Catalog
/-! 80a:1. Count elapsed days from purchase. Model thirty days as the inclusive upper bound. The last permitted day is the one that still qualifies while its successor fails. Apply the same limit independently to two purchases. Characterize when the newer batch still qualifies after the older one has expired. -/
namespace Talmud.TheLastAnimalInTheBatch
open Catalog

def words : List String := ["והטבח", "לוקח", "ושוחט", "לוקח", "ושוהה", "ובלבד", "שלא", "ישהה", "העגונה", "שבהן", "ל'", "יום:"]

abbrev within1912 (bought today : Nat) := bought ≤ today ∧ today ≤ bought + 30

theorem textualCase (b t : Nat) :
    ((words.drop 0).take 5 = ["והטבח", "לוקח", "ושוחט", "לוקח", "ושוהה"] ∧
     (words.drop 5).take 7 = ["ובלבד", "שלא", "ישהה", "העגונה", "שבהן", "ל'", "יום:"]) ∧
    ((within1912 b t ∧ ¬within1912 b (t+1)) ↔ t=b+30) := by
  refine ⟨by decide, ?_⟩
  unfold within1912
  omega

theorem consequence (a b t : Nat) :
    ((words.drop 5).take 7 = ["ובלבד", "שלא", "ישהה", "העגונה", "שבהן", "ל'", "יום:"]) ∧
    (a ≤ b → (within1912 b t ∧ ¬within1912 a t ↔ b ≤ t ∧ a+30 < t ∧ t ≤ b+30)) := by
  refine ⟨by decide, ?_⟩
  unfold within1912
  omega

end Talmud.TheLastAnimalInTheBatch
