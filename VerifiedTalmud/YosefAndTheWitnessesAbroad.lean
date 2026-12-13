import VerifiedTalmud.Catalog
/-! 41b:3. Fix the original loan as witnessed. On the account taught by Rav Yosef, adding the express stipulation changes compliance precisely for repayment without witnesses. Under an express condition, a repayment can satisfy the condition while lacking local witnesses exactly in the modeled case that witnesses were present but are now abroad. This considers the content of the plea, without judging its truth. -/
namespace Talmud.YosefAndTheWitnessesAbroad
open Catalog

def words : List String := ["רב", "יוסף", "מתני", "הכי", "אמר", "רב", "יהודה", "אמר", "רב", "אסי", "המלוה", "את", "חבירו", "בעדים", "אינו", "צריך", "לפורעו", "בעדים", "ואם", "אמר", "אל", "תפרעני", "אלא", "בעדים", "צריך", "לפורעו", "בעדים", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "יכול", "לומר", "לו", "פרעתיך", "בפני", "פלוני", "ופלוני", "והלכו", "להם", "למדינת", "הים"]

def met (specified witnessed : Bool) := !specified || witnessed
def localEvidence (witnessed abroad : Bool) := witnessed && !abroad

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav-assi» then decide ((words.drop 8).take 2 = ["רב", "אסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 1 = ["דשמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["המלוה", "את", "חבירו", "בעדים", "אינו", "צריך", "לפורעו", "בעדים"] ∧
     (words.drop 20).take 7 = ["אל", "תפרעני", "אלא", "בעדים", "צריך", "לפורעו", "בעדים"]) ∧
    (met true w ≠ met false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 8 = ["פרעתיך", "בפני", "פלוני", "ופלוני", "והלכו", "להם", "למדינת", "הים"] ∧
     (words.drop 15).take 3 = ["צריך", "לפורעו", "בעדים"]) ∧
    ((met true w = true ∧ localEvidence w a = false) ↔ w = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.YosefAndTheWitnessesAbroad
