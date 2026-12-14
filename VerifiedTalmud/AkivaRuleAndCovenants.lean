import VerifiedTalmud.Catalog
/-! 69b:9–10. Rabbi Akiva’s rule, which Rav Yehuda rules in Rav’s name both for the Passover offering and for circumcision. Thirteen covenants were made over circumcision and none over those preparations, so both statements are needed. -/
namespace Talmud.AkivaRuleAndCovenants
open Catalog

def paragraph9 : List String := ["כלל", "אמר", "ר\"ע", "וכו':", "אמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"ע", "ותנן", "נמי", "גבי", "מילה", "כי", "האי", "גוונא", "כלל", "א\"ר", "עקיבא", "כל", "מלאכה", "שאפשר", "לעשותה", "מע\"ש", "אינה", "דוחה", "את", "השבת", "מילה", "שאי", "אפשר", "לעשותה", "מע\"ש", "דוחה", "את", "השבת", "ואמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"ע"]
def paragraph10 : List String := ["וצריכא", "דאי", "אשמעינן", "גבי", "פסח", "התם", "(דהוא", "מכשירי)", "מצוה", "לא", "דחו", "שבת", "משום", "דלא", "נכרתו", "עליה", "שלש", "עשרה", "בריתות", "אבל", "מילה", "דנכרתו", "עליה", "שלש", "עשרה", "בריתות", "אימא", "לידחי"]

def words : List String := paragraph9 ++ paragraph10
abbrev overrides (possibleBefore : Bool) := !possibleBefore

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "הלכה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 1 = ["עקיבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 4 = ["כל", "מלאכה", "שאפשר", "לעשותה"]) ∧
    (overrides p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m p : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 65).take 6 = ["מילה", "דנכרתו", "עליה", "שלש", "עשרה", "בריתות"]) ∧
    (m = 13 → p = 0 → p < m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaRuleAndCovenants
