import VerifiedTalmud.Catalog
/-! 19b:15–16. It forbids him to eat, reading “I will eat” as “I will not eat”, unlike our mishna; the flags mark that wording and being urged to eat. The wording means “I will eat” except where people urge him to eat, when it is a refusal. -/
namespace Talmud.OathToEatWhenUrged
open Catalog

def paragraph15 : List String := ["גמ׳", "למימרא", "דשאוכל", "דאכילנא", "משמע", "ורמינהי", "שבועה", "לא", "אוכל", "לך", "שבועה", "שאוכל", "לך", "לא", "שבועה", "שלא", "אוכל", "לך", "אסור"]
def paragraph16 : List String := ["אמר", "אביי", "לעולם", "דאכילנא", "משמע", "לא", "קשיא", "כאן", "במסרבין", "בו", "לאכול", "כאן", "בשאין"]

def words : List String := paragraph15 ++ paragraph16
abbrev forbidsEating (saidIWillEat urged : Bool) : Bool := saidIWillEat && urged

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 5 = ["שבועה", "שלא", "אוכל", "לך", "אסור"]) ∧
    (forbidsEating true true = true ∧ forbidsEating false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 6 = ["כאן", "במסרבין", "בו", "לאכול", "כאן", "בשאין"]) ∧
    (forbidsEating true false = false ∧ forbidsEating s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OathToEatWhenUrged
