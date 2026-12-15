import VerifiedTalmud.Catalog
/-! 44b:1–2. Compare the human wall cases holding the person’s knowledge fixed. Each ruling is represented by whether use is permitted. The relevant awareness is that of the person serving as the partition. -/
namespace Talmud.KnowledgeOfServingAsAPartition
open Catalog

def paragraph1 : List String := ["אלא", "אדם", "אאדם", "קשיא"]
def paragraph2 : List String := ["אדם", "אאדם", "נמי", "לא", "קשיא", "כאן", "לדעת", "כאן", "שלא", "מדעת"]

def words : List String := paragraph1 ++ paragraph2
abbrev fits (aware permits : Bool) := permits = !aware

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["אלא", "אדם", "אאדם", "קשיא"]) ∧
    (¬ (fits a true ∧ fits a false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p q : Bool) :
    ((words.drop 4).take 10 = ["אדם", "אאדם", "נמי", "לא", "קשיא", "כאן", "לדעת", "כאן", "שלא", "מדעת"]) ∧
    ((fits p false ∧ fits q true) ↔ p = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.KnowledgeOfServingAsAPartition
