import VerifiedTalmud.Catalog
/-! 132a:17. A firstborn mixed into a hundred animals that a hundred different people slaughter: each can claim his animal may be the firstborn, so all are exempt. He is exempt for only one animal, the one that may be the firstborn. -/
namespace Talmud.FirstbornAmongAHundred
open Catalog

def words : List String := ["מתני׳", "בכור", "שנתערב", "במאה", "בזמן", "שמאה", "שוחטין", "את", "כולן", "פוטרים", "את", "כולן", "אחד", "שוחט", "את", "כולן", "פוטרים", "לו", "אחד"]

abbrev exemptAnimals (oneSlaughtersAll : Bool) (total : Nat) : Nat := if oneSlaughtersAll then 1 else total

theorem textualCase (n : Nat) :
    ((words.drop 4).take 8 = ["בזמן", "שמאה", "שוחטין", "את", "כולן", "פוטרים", "את", "כולן"]) ∧
    (n = exemptAnimals false 100 → n = 100) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (n : Nat) :
    ((words.drop 12).take 7 = ["אחד", "שוחט", "את", "כולן", "פוטרים", "לו", "אחד"]) ∧
    (n = exemptAnimals true 100 → n = 1) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.FirstbornAmongAHundred
