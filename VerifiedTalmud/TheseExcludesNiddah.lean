import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60a:9–10. A true flag marks a union on the list the verse calls “these”. The baraita follows the exclusion. -/
namespace Talmud.TheseExcludesNiddah
open Catalog

def paragraph9 : List String := ["ורבנן", "אלה", "הפסיק", "הענין", "ורבי", "אליעזר", "בן", "יעקב", "אמר", "אלה", "למעוטי", "נדה"]
def paragraph10 : List String := ["כמאן", "אזלא", "הא", "דתניא", "מאלה", "אתה", "עושה", "חלל", "ואי", "אתה", "עושה", "חלל", "מנדה", "כמאן", "כרבי", "אליעזר", "בן", "יעקב", "ורבי", "אליעזר", "בן", "יעקב", "נכתביה", "לאלה", "לבסוף", "קשיא"]

def words : List String := paragraph9 ++ paragraph10
abbrev makesHalal (listed : Bool) := listed


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-60a» then decide ((paragraph9.drop 4).take 4 = ["ורבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (l : Bool) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    (((words.drop 9).take 3 = ["אלה", "למעוטי", "נדה"]) ∧
    (makesHalal l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    (((words.drop 16).take 9 = ["מאלה", "אתה", "עושה", "חלל", "ואי", "אתה", "עושה", "חלל", "מנדה"]) ∧
    (makesHalal true ≠ makesHalal false ∧ (makesHalal a = makesHalal b ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheseExcludesNiddah
