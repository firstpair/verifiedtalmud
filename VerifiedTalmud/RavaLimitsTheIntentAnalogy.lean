import VerifiedTalmud.Catalog
/-! 26a:1. Rava could treat the unintentional case like the intentional one to impose a stringency. The flags mark intent in the case being judged, intent in its comparator and a stricter outcome. No. Neither direction licenses leniency under the proposed inference. The model tests the inference alone. -/
namespace Talmud.RavaLimitsTheIntentAnalogy
open Catalog

def words : List String := ["ורבא", "אמר", "לך", "עד", "כאן", "לא", "קאמר", "ר'", "יהודה", "שאין", "מתכוין", "כמתכוין", "אלא", "לחומרא", "אבל", "מתכוין", "כשאין", "מתכוין", "לקולא", "לא"]

abbrev transfer (fromIntent toIntent stricter : Bool) := !fromIntent && toIntent && stricter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["שאין", "מתכוין", "כמתכוין", "אלא", "לחומרא"]) ∧
    (transfer false true true = true ∧ transfer false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["אבל", "מתכוין", "כשאין", "מתכוין", "לקולא", "לא"]) ∧
    (transfer a b false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaLimitsTheIntentAnalogy
