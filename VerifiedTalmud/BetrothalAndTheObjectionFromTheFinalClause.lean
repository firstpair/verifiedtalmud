import VerifiedTalmud.Catalog
/-! 29b:26–27. Read the proposed restriction as a necessary condition for prohibited payment within the clause under discussion. The objection combines forbidden payment with effective betrothal. It challenges a uniform reading before the attribution question is settled. -/
namespace Talmud.BetrothalAndTheObjectionFromTheFinalClause
open Catalog

def paragraph26 : List String := ["ל\"א", "כי", "קתני", "הא", "בעריות", "שאין", "קדושין", "תופסין", "בה"]
def paragraph27 : List String := ["והא", "קתני", "סיפא", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "אתננה", "אסור", "והא", "הני", "קדושין", "תופסין", "בהן", "הא", "מני"]

def words : List String := paragraph26 ++ paragraph27
abbrev restriction67 (forbidden effective : Bool) := forbidden = true → effective = false

theorem textualCase (f : Bool) :
    ((words.drop 4).take 5 = ["בעריות", "שאין", "קדושין", "תופסין", "בה"]) ∧
    (restriction67 f true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 12).take 9 = ["אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "אתננה", "אסור"] ∧
     (words.drop 21).take 5 = ["והא", "הני", "קדושין", "תופסין", "בהן"]) ∧
    (¬ restriction67 true true ∧ restriction67 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalAndTheObjectionFromTheFinalClause
