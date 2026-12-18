import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29b:4–5. Assume the acknowledgment was made. Compare the debtor’s own designation with responses to the creditor’s designation. -/
namespace Talmud.WitnessDesignation
open Catalog

inductive Case where | debtor | silent | objects deriving DecidableEq
def effect (report issuer : Person) (c : Case) :=
  report = «rav-yehudah-b-yechezkel» ∧ issuer = «rav» ∧ c ≠ .objects
def attribution4 : List String := ["ההוא", "דאכמין", "עדים", "בקיברא", "לחבריה", "א\"ל", "מנה", "לי", "בידך", "אמר", "ליה", "הן", "חיי", "ומיתי", "ליהוו", "עלך", "סהדי", "אמר", "ליה", "לא", "א\"ר", "שמעון", "הא", "א\"ל", "לא"]
def attribution5 : List String := ["אמר", "רבינא", "ואיתימא", "רב", "פפא", "שמע", "מינה", "מהא", "הא", "דאמר", "רב", "יהודה", "אמר", "רב", "צריך", "שיאמר", "אתם", "עדיי", "לא", "שנא", "כי", "אמר", "לוה", "ולא", "שנא", "כי", "אמר", "מלוה", "ושתיק", "לוה", "טעמא", "דאמר", "לוה", "לא", "אבל", "אי", "שתיק", "הכי", "נמי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-graveyard-designation» then decide ((attribution4.drop 21).take 2 = ["שמעון", "הא"]) else
  if p = «ravina-unspecified» then decide ((attribution5.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-pappa» then decide ((attribution5.drop 3).take 2 = ["רב", "פפא"]) else
  false

theorem accepted (c : Case) : (participant «rabbi-shimon-graveyard-designation» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-pappa» = true) ∧
    (effect «rav-yehudah-b-yechezkel» «rav» c ↔ c = .debtor ∨ c = .silent) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [effect]
theorem distinct (c : Case) : (participant «rabbi-shimon-graveyard-designation» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-pappa» = true) ∧
    ((effect «rav-yehudah-b-yechezkel» «rav» .debtor ∧ ¬ effect «rav-yehudah-b-yechezkel» «rav» c) ↔ c = .objects) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [effect]

end Talmud.WitnessDesignation
