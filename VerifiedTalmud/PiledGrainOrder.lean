import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 127a:3. Compare the reported and emended assignments of the permissive opinion. -/
namespace Talmud.PiledGrainOrder
open Catalog

def words : List String := ["תנו", "רבנן", "תבואה", "צבורה", "בזמן", "שהתחיל", "בה", "מע\"ש", "מותר", "להסתפק", "ממנה", "בשבת", "ואם", "לאו", "אסור", "להסתפק", "ממנה", "בשבת", "דברי", "ר\"ש", "ר'", "אחא", "מתיר", "כלפי", "לייא", "אלא", "אימא", "דברי", "ר'", "אחא", "ורבי", "שמעון", "מתיר"]

def permits (p : Person) (corrected started : Bool) :=
  started = true ∨ (p = «shimon-bar-yochai» ↔ corrected = true)

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 27).take 3 = ["דברי", "ר'", "אחא"]) else
  false

theorem reversal (started : Bool) :
    (participant «rav-aha» = true) ∧
    ((permits «shimon-bar-yochai» true started ∧ ¬ permits «shimon-bar-yochai» false started) ↔ started = false) := by
  refine ⟨by decide, ?_⟩
  cases started <;> simp [permits]
theorem lastWords : (participant «rav-aha» = true) ∧
    (words[19]? = some "ר\"ש" ∧ words.drop 30 = ["ורבי","שמעון","מתיר"] ∧
    permits «shimon-bar-yochai» true false) := by
  refine ⟨by decide, ?_⟩
  simp [words,permits]

end Talmud.PiledGrainOrder
