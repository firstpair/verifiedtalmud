import VerifiedTalmud.Catalog
/-! 75b:3–5. A person does not mention his own calamity first. The first flag says the condition precedes the act, the second that death is mentioned first. The condition must precede the act. Shmuel’s wording puts the condition first and does not lead with death. -/
namespace Talmud.ConditionBeforeTheAct
open Catalog

def paragraph3 : List String := ["אתקין", "שמואל", "בגיטא", "דשכיב", "מרע", "אם", "לא", "מתי", "לא", "יהא", "גט", "ואם", "מתי", "יהא", "גט"]
def paragraph4 : List String := ["ולימא", "אם", "מתי", "יהא", "גט", "ואם", "לא", "מתי", "לא", "יהא", "גט", "לא", "מקדים", "איניש", "פורענותא", "לנפשיה"]
def paragraph5 : List String := ["ולימא", "לא", "יהא", "גט", "אם", "לא", "מתי", "בעינן", "תנאי", "קודם", "למעשה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev wordingOk (conditionFirst deathFirst : Bool) : Bool := conditionFirst && !deathFirst

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אתקין", "שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 5 = ["לא", "מקדים", "איניש", "פורענותא", "לנפשיה"]) ∧
    (wordingOk c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 4 = ["בעינן", "תנאי", "קודם", "למעשה"]) ∧
    (wordingOk false d = false ∧ wordingOk true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ConditionBeforeTheAct
