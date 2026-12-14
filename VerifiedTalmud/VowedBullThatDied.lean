import VerifiedTalmud.Catalog
/-! 20b:1–2. The flags mark that the man who vowed stood trial and that the assessment was made in his lifetime. Standing trial liens his property; the assessment only discloses the amount. The flags mark that he said “it is incumbent upon me” and that the bull died or the house fell. Only the obligation he took upon himself survives the loss. -/
namespace Talmud.VowedBullThatDied
open Catalog

def paragraph1 : List String := ["מהו", "דתימא", "כיון", "דלא", "אמדוהו", "לא", "אישתעבוד", "נכסי", "קמ\"ל", "כיון", "דעמד", "בדין", "אישתעבודי", "אישתעבוד", "נכסי", "ואומדנא", "גלויי", "מילתא", "בעלמא", "הוא:"]
def paragraph2 : List String := ["מתני׳", "שור", "זה", "עולה", "ובית", "זה", "קרבן", "ומת", "השור", "ונפל", "הבית", "פטור", "מלשלם", "שור", "זה", "עלי", "עולה", "ובית", "זה", "עלי", "קרבן", "מת", "השור", "ונפל", "הבית", "חייב", "לשלם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev heirsPay (stoodTrial assessed : Bool) : Bool := stoodTrial
abbrev payValue (onMe destroyed : Bool) : Bool := onMe && destroyed

theorem textualCase (s a : Bool) :
    ((words.drop 9).take 6 = ["כיון", "דעמד", "בדין", "אישתעבודי", "אישתעבוד", "נכסי"]) ∧
    (heirsPay true a = true ∧ (heirsPay s a = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (o d : Bool) :
    ((words.drop 33).take 8 = ["שור", "זה", "עלי", "עולה", "ובית", "זה", "עלי", "קרבן"]) ∧
    (payValue false true = false ∧ payValue true true = true ∧ (payValue o d = true → o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.VowedBullThatDied
