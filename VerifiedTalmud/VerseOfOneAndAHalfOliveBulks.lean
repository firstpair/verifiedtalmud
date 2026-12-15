import VerifiedTalmud.Catalog
/-! 71b:6–7. The first flag marks that the dispute concerns awareness before designation, the second Rabbi Yohanan (otherwise Reish Lakish). On the first reading Rabbi Yohanan sets the verse in a case of an olive-bulk and a half; on the second Reish Lakish sets it after atonement; the other combinations are not discussed and are modeled as none. The first flag marks a definite guilt-offering, the second the view Ulla cites. On that view no prior knowledge is required for it; other offerings are modeled as still requiring it. -/
namespace Talmud.VerseOfOneAndAHalfOliveBulks
open Catalog

def paragraph6 : List String := ["ודילמא", "ספוקי", "מספקא", "ליה", "ואם", "תימצי", "לומר", "קאמר", "אם", "תימצי", "לומר", "קודם", "הפרשה", "פליגי", "בה", "רבי", "יוחנן", "היכי", "מוקי", "ליה", "לקרא", "בכזית", "ומחצה", "ואם", "תימצי", "לומר", "לאחר", "הפרשה", "פליגי", "ריש", "לקיש", "היכי", "מוקי", "ליה", "לקרא", "בלאחר", "כפרה:"]
def paragraph7 : List String := ["אמר", "עולא", "למאן", "דאמר", "אשם", "ודאי", "לא", "בעיא", "ידיעה", "בתחילה"]

def words : List String := paragraph6 ++ paragraph7
abbrev verseCase (disputeBeforeDesignation yohanan : Bool) : Option String := if disputeBeforeDesignation && yohanan then some "olive-bulk and a half" else if !disputeBeforeDesignation && !yohanan then some "after atonement" else none
abbrev needsPriorKnowledge (definiteGuilt noKnowledgeView : Bool) := !(definiteGuilt && noKnowledgeView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 2 = ["ריש", "לקיש"]) else
  if p = «ulla» then decide ((words.drop 37).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 15).take 8 = ["רבי", "יוחנן", "היכי", "מוקי", "ליה", "לקרא", "בכזית", "ומחצה"]) ∧
    (verseCase true true = some "olive-bulk and a half" ∧ verseCase false false = some "after atonement" ∧ verseCase true false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 39).take 8 = ["למאן", "דאמר", "אשם", "ודאי", "לא", "בעיא", "ידיעה", "בתחילה"]) ∧
    (needsPriorKnowledge true true = false ∧ needsPriorKnowledge false v = true ∧ needsPriorKnowledge d false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

end Talmud.VerseOfOneAndAHalfOliveBulks
