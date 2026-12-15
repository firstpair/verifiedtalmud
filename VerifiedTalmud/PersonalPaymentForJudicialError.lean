import VerifiedTalmud.Catalog
import VerifiedTalmud.InformerOnRabbiAbbasSilk
/-! 28b:8. Fix an error causing the stated loss under this mishna. The first coordinate records a standing decision. Compare only personal compensation in these cases. Allow zero loss as a boundary case. -/
namespace Talmud.PersonalPaymentForJudicialError
open Catalog

def words : List String := ["מתני'", "דן", "את", "הדין", "זיכה", "את", "החייב", "וחייב", "את", "הזכאי", "טימא", "את", "הטהור", "וטיהר", "את", "הטמא", "מה", "שעשה", "עשוי", "וישלם", "מביתו", "ואם", "היה", "מומחה", "לב\"ד", "פטור", "מלשלם:"]

abbrev outcome (expert : Bool) (loss : Nat) : Bool × Nat := (true, if expert then 0 else loss)

abbrev parallelWords := (words.drop 1).take 20

theorem textualCase (n : Nat) :
    ((words.drop 16).take 5 = ["מה", "שעשה", "עשוי", "וישלם", "מביתו"] ∧
     parallelWords = ((Talmud.InformerOnRabbiAbbasSilk.paragraph5).drop 4).take 20) ∧
    (outcome false n = (true,n)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 21).take 6 = ["ואם", "היה", "מומחה", "לב\"ד", "פטור", "מלשלם:"]) ∧
    ((outcome false n).2 ≠ (outcome true n).2 ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  change n ≠ (0 : Nat) ↔ 0 < n; omega

end Talmud.PersonalPaymentForJudicialError
