import VerifiedTalmud.Catalog
/-! 42a:1–3. Start with humiliation, depreciation and fine. The fourth head is compensation for pain. Use earnings to include finds. Distinguish these vested items from the disputed award after judgment without selecting a winner. -/
namespace Talmud.InheritedEarningsAndTheJudgmentDispute
open Catalog

def paragraph1 : List String := ["מעשה", "ידיה", "ומציאתה", "אע\"פ", "שלא", "גבתה", "מת", "האב", "הרי", "הן", "של", "אחין:"]
def paragraph2 : List String := ["גמ׳", "מאי", "קמ\"ל", "תנינא", "המפתה", "נותן", "שלשה", "דברים", "והאונס", "ארבעה", "המפתה", "נותן", "בושת", "ופגם", "וקנס", "מוסיף", "עליו", "אונס", "שנותן", "את", "הצער", "לאביה", "איצטריך", "ליה", "לאביה", "נמי", "פשיטא", "מדקא", "יהיב", "מפתה", "דאי", "לעצמה", "אמאי", "יהיב", "מפתה", "מדעתה", "עבד"]
def paragraph3 : List String := ["עמדה", "בדין", "איצטריכא", "ליה", "פלוגתא", "דר\"ש", "ורבנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev heads (pain : Bool) := if pain then 3 + 1 else 3
abbrev contested (earnings judgment collected : Bool) := !earnings && judgment && !collected

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 54).take 1 = ["דר\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 6 = ["המפתה", "נותן", "שלשה", "דברים", "והאונס", "ארבעה"] ∧
     (words.drop 27).take 6 = ["מוסיף", "עליו", "אונס", "שנותן", "את", "הצער"]) ∧
    (heads p = 4 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e j : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["מעשה", "ידיה", "ומציאתה", "אע\"פ", "שלא", "גבתה"] ∧
     (words.drop 49).take 7 = ["עמדה", "בדין", "איצטריכא", "ליה", "פלוגתא", "דר\"ש", "ורבנן"]) ∧
    (contested e j false = true ↔ e = false ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases j <;> decide

end Talmud.InheritedEarningsAndTheJudgmentDispute
