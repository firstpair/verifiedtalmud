import VerifiedTalmud.Catalog
/-! 29a:8–10. A separate instruction about taking back a deposit prevents substitution in the mishna. Leave Kahana’s numbered identity open. Compare the two hypothetical formulations without a deposit. The separate objection citing Rabban Shimon ben Gamliel also rules out relying on illness alone. -/
namespace Talmud.IllnessAndTheSecondAgent
open Catalog

def paragraph8 : List String := ["מתני׳", "המביא", "גט", "בא\"י", "וחלה", "הרי", "זה", "משלחו", "ביד", "אחר", "ואם", "אמר", "לו", "טול", "לי", "הימנה", "חפץ", "פלוני", "לא", "ישלחנו", "ביד", "אחר", "שאין", "רצונו", "שיהא", "פקדונו", "ביד", "אחר:"]
def paragraph9 : List String := ["גמ׳", "אמר", "רב", "כהנא", "חלה", "תנן", "פשיטא", "חלה", "קתני", "מהו", "דתימא", "ה\"ה", "אע\"ג", "דלא", "חלה", "והאי", "דקתני", "חלה", "אורחא", "דמילתא", "קתני", "קמ\"ל"]
def paragraph10 : List String := ["היכי", "דמי", "אי", "דא\"ל", "הולך", "אע\"ג", "דלא", "חלה", "נמי", "ואי", "דא\"ל", "את", "הולך", "אפי'", "חלה", "נמי", "לא", "ואי", "רשב\"ג", "אפילו", "חלה", "נמי", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev dissenter := «rabban-shimon-b-gamliel-(ii)»
abbrev initial (ill deposit : Bool) := ill && !deposit
abbrev wording (personal deposit : Bool) := !personal && !deposit

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 68).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 9 = ["המביא", "גט", "בא\"י", "וחלה", "הרי", "זה", "משלחו", "ביד", "אחר"] ∧
     (words.drop 18).take 4 = ["לא", "ישלחנו", "ביד", "אחר"] ∧
     (words.drop 29).take 5 = ["אמר", "רב", "כהנא", "חלה", "תנן"]) ∧
    (initial true d ≠ initial false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 52).take 3 = ["אי", "דא\"ל", "הולך"] ∧
     (words.drop 59).take 4 = ["ואי", "דא\"ל", "את", "הולך"] ∧
     (words.drop 67).take 6 = ["ואי", "רשב\"ג", "אפילו", "חלה", "נמי", "לא"]) ∧
    (dissenter = «rabban-shimon-b-gamliel-(ii)» ∧ (initial i false ≠ wording p false ↔ i = p)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.IllnessAndTheSecondAgent
