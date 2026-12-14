import VerifiedTalmud.Catalog
/-! 19a:4–7. The first flag records certain prior knowledge, the second that uncertain knowledge is counted, the third that the case is one of impurity. Reish Lakish instead assigns the baraita to Rabbi Yishmael. Outside the impurity case the third flag is false, and liability then needs certain knowledge. This removes the contradiction between his two statements. -/
namespace Talmud.DoubtfulKnowledgeAsKnowledge
open Catalog

def paragraph4 : List String := ["אמר", "ריש", "לקיש", "הא", "מני", "רבי", "ישמעאל", "היא", "דלא", "בעי", "ידיעה", "בתחלה", "רבי", "יוחנן", "אמר", "אפילו", "תימא", "רבנן", "כאן", "עשו", "ספק", "ידיעה", "כידיעה"]
def paragraph5 : List String := ["סלקא", "דעתך", "כאן", "עשו", "והוא", "הדין", "לכל", "התורה", "כולה", "קשיא", "דרבי", "יוחנן", "אדרבי", "יוחנן"]
def paragraph6 : List String := ["קשיא", "דריש", "לקיש", "אדריש", "לקיש"]
def paragraph7 : List String := ["בשלמא", "דר'", "יוחנן", "אדר\"י", "לא", "קשיא", "כאן", "עשו", "אבל", "בכל", "התורה", "כולה", "לא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev liable (priorKnowledge doubtCounts impurityCase : Bool) := priorKnowledge || (doubtCounts && impurityCase)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["אמר", "ריש", "לקיש", "הא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 3 = ["רבי", "ישמעאל", "היא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 4 = ["רבי", "יוחנן", "אמר", "אפילו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["כאן", "עשו", "ספק", "ידיעה", "כידיעה"]) ∧
    (liable k true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 7 = ["כאן", "עשו", "אבל", "בכל", "התורה", "כולה", "לא"]) ∧
    (liable false d false = false ∧ (liable k d false = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.DoubtfulKnowledgeAsKnowledge
