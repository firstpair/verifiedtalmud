import VerifiedTalmud.Catalog
/-! 37b:9–10. Model only the stated continuation of servitude. The identity of the master is left open. The question provisionally predicts service before despair and release afterward. At either time one intention defeats that prediction. -/
namespace Talmud.IntentionAndDespairAtRedemption
open Catalog

def paragraph9 : List String := ["מתני׳", "עבד", "שנשבה", "ופדאוהו", "אם", "לשום", "עבד", "ישתעבד", "אם", "לשום", "בן", "חורין", "לא", "ישתעבד", "רשב\"ג", "אומר", "בין", "כך", "ובין", "כך", "ישתעבד:"]
def paragraph10 : List String := ["גמ׳", "במאי", "עסקינן", "אילימא", "לפני", "יאוש", "לשום", "בן", "חורין", "אמאי", "לא", "ישתעבד", "אלא", "לאחר", "יאוש", "לשום", "עבד", "אמאי", "ישתעבד"]

def words : List String := paragraph9 ++ paragraph10
abbrev serves (unconditional forService : Bool) := unconditional || forService
abbrev timingAlone (despaired : Bool) := !despaired

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 10 = ["אם", "לשום", "עבד", "ישתעבד", "אם", "לשום", "בן", "חורין", "לא", "ישתעבד"] ∧
     (words.drop 14).take 7 = ["רשב\"ג", "אומר", "בין", "כך", "ובין", "כך", "ישתעבד:"]) ∧
    (serves true s ≠ serves false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 9 = ["אילימא", "לפני", "יאוש", "לשום", "בן", "חורין", "אמאי", "לא", "ישתעבד"] ∧
     (words.drop 33).take 7 = ["אלא", "לאחר", "יאוש", "לשום", "עבד", "אמאי", "ישתעבד"]) ∧
    ((timingAlone d ≠ serves false false ↔ d = false) ∧ (timingAlone d ≠ serves false true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.IntentionAndDespairAtRedemption
